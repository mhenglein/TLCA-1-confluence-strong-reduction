# Separate question about the beta-only subsystem

The main theorem and the mixed-bracket extension are proved in [the mathematical account](../paper/strong-reduction.pdf). The following idea is unverified. It records a possible independent proof of David’s Proposition 42. The extension gives strong joins for these peaks, but a join using only the beta subsystem would be a different result.

## Independent route to Proposition 42, without eta

The following possible replacement for the finiteness argument uses a Z map. Define a • b by cases. It computes I and K. When a = S c d, return c b (d b) unless c and d are shapes, in which case fully apply both shapes to b. To apply a shape, I returns the argument, K u returns u, and S c d returns the ordinary application of its two applied branches. When a = S c and c and b are shapes, take fresh x and return Bx ((apply c x) • (apply b x)). Otherwise return a b. Recursion decreases the combined size. Set F on terms by replacing every application bottom up with •.

Prove a b →* a • b, that • is monotone in both arguments, and that substitution through • can be followed by reduction to • of the substituted arguments. Show F (Bx t) = Bx (F t). For every beta-only step t → u aim at u →* F t →* F u. The interesting case is the weak S step when both arguments develop to shapes. Then the second inequality uses the substitution property for •. This is a candidate independent repair of Proposition 42, not a proof of Theorem 13.
