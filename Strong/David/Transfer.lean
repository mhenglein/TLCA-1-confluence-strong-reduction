import Strong.David.Diamond

namespace Strong.David
open Term

theorem strip {a b c} (h : Dev a b) (g : Star Dev a c) :
    ∃ d, Star Dev b d ∧ Dev c d := by
  induction g generalizing b with
  | refl => exact ⟨_, .refl, h⟩
  | cons f _ ih =>
    obtain ⟨u, hu, fu⟩ := diamond _ h f
    obtain ⟨d, ud, cd⟩ := ih fu
    exact ⟨d, .cons hu ud, cd⟩

theorem devConfluent : Confluent Dev := by
  intro a b c h g
  induction h generalizing c with
  | refl => exact ⟨_, g, .refl⟩
  | cons f _ ih =>
    obtain ⟨u, fu, cu⟩ := strip f g
    obtain ⟨d, bd, ud⟩ := ih fu
    exact ⟨_, bd, .cons cu ud⟩

theorem devReadback {a b u} (h : Star Dev a b) (p : Code a u) :
    ∃ v, Code b v ∧ Red u v := by
  induction h generalizing u with
  | refl => exact ⟨_, p, .refl⟩
  | cons f _ ih =>
    obtain ⟨_, _, pa, pb, r⟩ := f.project
    obtain ⟨_, q, g⟩ := ih pb
    rw [p.unique pa]
    exact ⟨_, q, r.trans g⟩

structure Joined (a b : Term) : Prop where
  left : Pure a
  right : Pure b
  meet : ∃ c, Star Dev a c ∧ Star Dev b c

namespace Joined
variable {a b c d : Term}

theorem refl (h : Pure a) : Joined a a := ⟨h, h, _, .refl, .refl⟩
theorem single (h : Dev a b) : Joined a b := ⟨h.source, h.target, _, .single h, .refl⟩

theorem symm (h : Joined a b) : Joined b a := by
  obtain ⟨_, f, g⟩ := h.meet
  exact ⟨h.right, h.left, _, g, f⟩

theorem trans (h : Joined a b) (g : Joined b c) : Joined a c := by
  obtain ⟨_, f, j⟩ := h.meet
  obtain ⟨_, k, l⟩ := g.meet
  obtain ⟨_, r, s⟩ := devConfluent j k
  exact ⟨h.left, g.right, _, f.trans r, l.trans s⟩

theorem abs (x : Nat) (h : Joined a b) : Joined (block x a) (block x b) := by
  obtain ⟨_, f, g⟩ := h.meet
  exact ⟨.abs _ h.left, .abs _ h.right, _,
    Star.lift (block x) (Dev.abs x) f, Star.lift (block x) (Dev.abs x) g⟩

theorem app (h : Joined a b) (g : Joined c d) : Joined (a ◇ c) (b ◇ d) := by
  obtain ⟨u, f, j⟩ := h.meet
  obtain ⟨_, k, l⟩ := g.meet
  have pu : Pure u := by
    have : ∀ {t w}, Pure t → Star Dev t w → Pure w := by
      intro t w ht r
      induction r with
      | refl => exact ht
      | cons d _ ih => exact ih d.target
    exact this h.left f
  exact ⟨.app h.left g.left, .app h.right g.right, _,
    (Star.lift (· ◇ c) (fun r => Dev.app r g.left.refl) f).trans
        (Star.lift (u ◇ ·) (Dev.app pu.refl) k),
    (Star.lift (· ◇ d) (fun r => Dev.app r g.right.refl) j).trans
        (Star.lift (u ◇ ·) (Dev.app pu.refl) l)⟩

theorem project (h : Joined a b) (p : Code a c) (q : Code b d) :
    ∃ w, Red c w ∧ Red d w := by
  obtain ⟨_, f, g⟩ := h.meet
  obtain ⟨u, pu, r⟩ := devReadback f p
  obtain ⟨v, pv, s⟩ := devReadback g q
  rw [pu.unique pv] at r
  exact ⟨_, r, s⟩

end Joined

def iMark := block 0 (var 0)
def kMark := block 0 (block 1 (var 0))
def sMark := block 0 (block 1 (block 2 (var 0 ◇ var 2 ◇ (var 1 ◇ var 2))))

def mark : Term → Term
  | var i => var i
  | I => iMark
  | K => kMark
  | S => sMark
  | app a b => mark a ◇ mark b

theorem readMark (a : Term) : Code (mark a) a := by
  induction a with
  | var i => exact .v _
  | I => exact .abs 0 (.v 0)
  | K => exact .abs 0 (.abs 1 (.v 0))
  | S => exact .abs 0 (.abs 1 (.abs 2 (.app (.app (.v 0) (.v 2)) (.app (.v 1) (.v 2)))))
  | app a b ia ib => exact .app ia ib

theorem pureMark (a : Term) : Pure (mark a) := ⟨_, readMark a⟩
theorem joinMark (a : Term) : Joined (mark a) (mark a) := .refl (pureMark a)

theorem mark_i {a} (ha : Pure a) : Joined (iMark ◇ a) a :=
  .single (.beta 0 (.v 0) ha.refl)

theorem mark_k {a b} (ha : Pure a) (hb : Pure b) : Joined (kMark ◇ a ◇ b) a := by
  have d := Dev.beta 0 (Dev.abs 1 (.v 0)) ha.refl
  let z := bound a
  have f : occ z a = false := occ_bound (Nat.le_refl _)
  have e : subst 0 a (block 1 (var 0)) = block z a := by
    rw [block_fresh f]; rfl
  rw [e] at d
  have g := Dev.beta z ha.refl hb.refl
  rw [subst_fresh f] at g
  exact (Joined.single (.app d hb.refl)).trans (.single g)

def sBody (a b : Term) (z : Nat) := a ◇ var z ◇ (b ◇ var z)

theorem s_first {a y z} (ay : occ y a = false) (az : occ z a = false) (yz : y ≠ z) :
    subst 0 a (block 1 (block 2 (sBody (var 0) (var 1) 2))) =
    block y (block z (sBody a (var y) z)) := by
  simp [sBody, block, occ, az, ay,
    distinctAtoms (Ne.symm yz), Ne.symm yz, subst, block_fresh az]

theorem s_second {a b y z} (ay : occ y a = false) (az : occ z a = false)
    (bz : occ z b = false) (yz : y ≠ z) :
    subst y b (block z (sBody a (var y) z)) = block z (sBody a b z) := by
  simp [sBody, block, occ, az, bz, distinctAtoms (Ne.symm yz),
    Ne.symm yz, subst, block_fresh az, block_fresh bz, subst_fresh ay]

theorem mark_s {a b c} (ha : Pure a) (hb : Pure b) (hc : Pure c) :
    Joined (sMark ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c)) := by
  let y := bound a
  let z := max (bound a) (bound b) + 1
  have ay : occ y a = false := occ_bound (Nat.le_refl _)
  have az : occ z a = false := occ_bound (by unfold z; omega)
  have bz : occ z b = false := occ_bound (by unfold z; omega)
  have yz : y ≠ z := by unfold y z; omega
  have p : Pure (sBody (var 0) (var 1) 2) := .app (.app (.v _) (.v _)) (.app (.v _) (.v _))
  have d := Dev.beta 0 (.abs 1 (.abs 2 p.refl)) ha.refl
  rw [s_first ay az yz] at d
  have q : Pure (sBody a (var y) z) := .app (.app ha (.v _)) (.app (.v _) (.v _))
  have e := Dev.beta y (.abs z q.refl) hb.refl
  rw [s_second ay az bz yz] at e
  have r : Pure (sBody a b z) := .app (.app ha (.v _)) (.app hb (.v _))
  have f := Dev.beta z r.refl hc.refl
  simp only [sBody, subst, subst_fresh az, subst_fresh bz, if_true] at f
  exact (Joined.single (.app (.app d hb.refl) hc.refl)).trans
    ((Joined.single (.app e hc.refl)).trans (.single f))

end Strong.David
