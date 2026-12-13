import Strong.David.Development

namespace Strong.David
open Term

theorem Dev.varInv {i b} (h : Dev (var i) b) : b = var i := by
  generalize e : var i = a at h
  cases h <;> try cases e
  · rfl
  · next x a _ _ => exact (shape_noVar (e.symm ▸ block_shape x a)).elim
  · next x a _ _ => exact (shape_noVar (e.symm ▸ block_shape x (a ◇ var x))).elim

theorem Dev.appInv {a b r} (h : Dev (a ◇ b) r) (p : Pure a) :
    (∃ a' b', Dev a a' ∧ Dev b b' ∧ r = a' ◇ b') ∨
    (∃ x t t' b', a = block x t ∧ Dev t t' ∧ Dev b b' ∧ r = subst x b' t') := by
  generalize e : a ◇ b = u at h
  cases h with
  | v => cases e
  | app d g => cases e; exact .inl ⟨_, _, d, g, rfl⟩
  | @beta x t t' b b' d g =>
    cases e; exact .inr ⟨_, _, _, _, rfl, d, g, rfl⟩
  | @abs x t _ _ => exact (p.noShapeApp b (e.symm ▸ block_shape x t)).elim
  | @eta x t _ _ _ => exact (p.noShapeApp b (e.symm ▸ block_shape x (t ◇ var x))).elim

theorem Dev.align {x y a b b'} (d : Dev b b') (e : block x a = block y b) :
    ∃ a', Dev a a' ∧ block x a' = block y b' := by
  have f : occ x (block y b) = false := by rw [← e, occ_block]; simp
  have g := (Dev.abs y d).fresh f
  have eq := block_inj (e.trans (block_open f).symm)
  rw [eq]
  exact ⟨_, d.sub y (.v x), block_open g⟩

theorem Dev.absInv {x a r} (h : Dev (block x a) r) :
    (∃ a', Dev a a' ∧ r = block x a') ∨
    (∃ f, a = f ◇ var x ∧ occ x f = false ∧ Dev f r) := by
  generalize e : block x a = u at h
  have s := block_shape x a
  rw [e] at s
  cases h with
  | v => exact (shape_noVar s).elim
  | app d _ => exact (d.source.noShapeApp _ s).elim
  | beta y d _ => exact ((Pure.abs y d.source).noShapeApp _ s).elim
  | abs y d =>
    obtain ⟨a', da, ea⟩ := d.align e
    exact .inl ⟨_, da, ea.symm⟩
  | @eta y f _ hy d =>
    rw [block_eta hy] at e
    have hx : occ x f = false := by
      have h : occ x (block x a) = false := by simp [occ_block]
      rw [e] at h
      simpa [occ] using h
    exact .inr ⟨_, block_inj (e.trans (block_eta hx).symm), hx, d⟩

def Meet (a b : Term) := ∃ c, Dev a c ∧ Dev b c

theorem Meet.flip {a b} (h : Meet a b) : Meet b a := by
  obtain ⟨c, f, g⟩ := h
  exact ⟨c, g, f⟩

def DiamondAt (a : Term) := ∀ {b c}, Dev a b → Dev a c → Meet b c

def Smaller (a : Term) := ∀ t, mass t < mass a → DiamondAt t

/-- Application against a marked substitution. If the operator was
eta-contracted, the residual peak starts at the smaller application f b. -/
theorem app_beta {x t t' b b' p q} (ih : Smaller (block x t ◇ b))
    (d : Dev (block x t) p) (g : Dev b q) (h : Dev t t') (j : Dev b b') :
    Meet (p ◇ q) (subst x b' t') := by
  have lt := mass_block x t
  rcases d.absInv with ⟨a, da, rfl⟩ | ⟨f, rfl, e, df⟩
  · obtain ⟨v, av, tv⟩ := ih _ (by simp only [mass]; omega) da h
    obtain ⟨w, qw, bw⟩ := ih _ (by simp only [mass]; omega) g j
    exact ⟨_, .beta x av qw, tv.sub x bw⟩
  · have dh := h.sub x j
    rw [subst, subst_fresh e] at dh
    simp only [subst] at dh
    exact ih (f ◇ b) (by simp only [mass] at *; omega) (.app df g) dh

theorem app_diamond {a b} (pa : Pure a) (ih : Smaller (a ◇ b)) :
    DiamondAt (a ◇ b) := by
  intro r s d e
  rcases d.appInv pa with ⟨a₁, b₁, ha, hb, rfl⟩ | ⟨x, t, t', c, rfl, ht, hc, rfl⟩
  · rcases e.appInv pa with ⟨a₂, b₂, ga, gb, rfl⟩ | ⟨y, u, u', v, rfl, hu, hv, rfl⟩
    · obtain ⟨p, hp, gp⟩ := ih a (by simp only [mass]; omega) ha ga
      obtain ⟨q, hq, gq⟩ := ih b (by simp only [mass]; omega) hb gb
      exact ⟨_, .app hp hq, .app gp gq⟩
    · exact app_beta ih ha hb hu hv
  · rcases e.appInv pa with ⟨a₂, b₂, ga, gb, rfl⟩ | ⟨y, u, u', v, eq, hu, hv, rfl⟩
    · exact (app_beta ih ga gb ht hc).flip
    · obtain ⟨t₂, h₂, eq₂⟩ := hu.align eq
      rw [← run_block y u', ← eq₂, run_block]
      have lt := mass_block x t
      obtain ⟨p, hp, gp⟩ := ih t (by simp only [mass]; omega) ht h₂
      obtain ⟨q, hq, gq⟩ := ih b (by simp only [mass]; omega) hc hv
      exact ⟨_, hp.sub x hq, gp.sub x gq⟩

/-- Abstraction against eta. A beta mark in f x can be moved back
to a development of f, by opening f's abstraction with x. -/
theorem abs_eta {x f a p} (ih : Smaller (block x (f ◇ var x)))
    (d : Dev (f ◇ var x) a) (e : occ x f = false) (g : Dev f p) :
    Meet (block x a) p := by
  have lt := mass_block x (f ◇ var x)
  have hf : DiamondAt f := ih f (by simp only [mass] at lt; omega)
  rcases d.appInv g.source with ⟨f', b, df, db, rfl⟩ | ⟨y, t, t', b, rfl, dt, db, rfl⟩
  · rw [db.varInv]
    obtain ⟨q, hq, pq⟩ := hf df g
    exact ⟨q, .eta x (df.fresh e) hq, pq⟩
  · rw [db.varInv, block_open ((Dev.abs y dt).fresh e)]
    exact hf (.abs y dt) g

theorem abs_diamond {x t} (ih : Smaller (block x t)) : DiamondAt (block x t) := by
  intro r s d e
  rcases d.absInv with ⟨a, ha, rfl⟩ | ⟨f, rfl, fx, hf⟩
  · rcases e.absInv with ⟨b, hb, rfl⟩ | ⟨g, rfl, gx, hg⟩
    · obtain ⟨c, ac, bc⟩ := ih t (mass_block x t) ha hb
      exact ⟨_, .abs x ac, .abs x bc⟩
    · exact abs_eta ih ha gx hg
  · rcases e.absInv with ⟨b, hb, rfl⟩ | ⟨g, eq, gx, hg⟩
    · exact (abs_eta ih hb fx hf).flip
    · cases eq
      have lt := mass_block x (f ◇ var x)
      exact ih f (by simp only [mass] at lt; omega) hf hg

theorem diamond (a : Term) : DiamondAt a := by
  induction a using (measure mass).wf.induction with
  | h a ih =>
    have smaller : Smaller a := fun t h => ih t h
    intro b c d e
    obtain ⟨u, p⟩ := d.source
    cases p with
    | v i => rw [d.varInv, e.varInv]; exact ⟨_, .v _, .v _⟩
    | app f _ => exact app_diamond ⟨_, f⟩ smaller d e
    | abs _ _ => exact abs_diamond smaller d e

end Strong.David
