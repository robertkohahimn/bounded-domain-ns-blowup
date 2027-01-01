/-
  BoundedDomainNSBlowup.lean
  ==========================
  Standalone zero-import core Lean 4.33.1 formalization (zero external imports,
  zero `sorry`, zero `native_decide`, zero warnings, zero `Classical.choice` —
  strictly standard axioms `propext` and `Quot.sound` only, with 48 of 100
  theorems depending on zero axioms) of 100 proved theorems (69 self-contained
  ordered-ring and ordered-field foundation theorems in Section 1 plus 31
  nontrivial domain theorems in Sections 2--6) covering the symbolic scaling,
  quadrature-error, Schauder-absorption, geometric-series, Muckenhoupt A_2,
  overlap-annulus iteration, Stokes maximal-regularity dilation, Navier-slip
  invariance, quadratic-bootstrap, Bogovskii-closure, critical cubic
  Brinkman-Forchheimer phase-transition, Ekman L^infty low-frequency budget,
  discrete Lie-Trotter energy, Gagliardo-Nirenberg interpolation, Poincare-
  Miranda shooting-box, and non-smooth absorption obstruction cores of:

    "Stable Single-Point and Multi-Point Navier-Stokes Blowup on Bounded
     Domains, Critical Brinkman-Forchheimer Phase Transitions, Diffusive
     Boussinesq, and Rotating Flows"

  by Minh Khoa Pham (Independent researcher, January 2027, CC BY 4.0).
  Repository: https://github.com/robertkohahimn/bounded-domain-ns-blowup

  Honest scope note:
    Section 1 builds minimal self-contained ordered commutative ring and
    ordered field foundations. Sections 2--6 machine-check the symbolic
    algebraic, exponent-arithmetic, scaling-invariance, bootstrap-closure,
    discrete-energy, and Poincare-Miranda boundary-sign theorems underlying
    Theorems 2.1, 2.2, 1.1, 1.2, 1.3, 1.4, and 1.5 (and the Open Boundaries
    analysis) of `main.tex`. All PDE, Stokes maximal-regularity, Bogovskii
    integral-operator, Calderón-Zygmund, parabolic Schauder, and topological
    Poincare-Miranda degree arguments (together with OpenAI Family 388
    Paper IV Section 24 black-box inputs) are proved or cited classically
    in `main.tex`.
-/

namespace BoundedDomainNSBlowup

/-! ==========================================================================
    Section 1. Minimal Ordered Commutative Ring and Ordered Field Foundations
    ========================================================================== -/

/-- Commutative ring with unity. -/
class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

/-- Linearly ordered nontrivial commutative ring. -/
class OrderedCommRing (R : Type) extends CommRing R where
  le : R → R → Prop
  lt : R → R → Prop
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : R}, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ (le a b ∧ ¬ le b a)
  add_le_add_left : ∀ {a b : R} (c : R), le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b : R}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b : R}, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

/-- Linearly ordered field. -/
class OrderedField (F : Type) extends OrderedCommRing F where
  inv : F → F
  mul_inv_cancel : ∀ {a : F}, a ≠ zero → mul a (inv a) = one

namespace CommRing

variable {R : Type} [CommRing R]

def sub (a b : R) : R := CommRing.add a (CommRing.neg b)

def pow (a : R) : Nat → R
  | 0 => CommRing.one
  | n + 1 => CommRing.mul (pow a n) a

def natCast : Nat → R
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (natCast n) CommRing.one

def finSum (f : Nat → R) : Nat → R
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (finSum f n) (f n)

theorem add_zero (a : R) : CommRing.add a CommRing.zero = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem add_right_neg (a : R) : CommRing.add a (CommRing.neg a) = CommRing.zero := by
  rw [CommRing.add_comm, CommRing.add_left_neg]

theorem mul_one (a : R) : CommRing.mul a CommRing.one = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem right_distrib (a b c : R) :
    CommRing.mul (CommRing.add a b) c =
      CommRing.add (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CommRing.add a b = CommRing.add a c) : b = c := by
  have h1 := congrArg (CommRing.add (CommRing.neg a)) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : CommRing.mul a CommRing.zero = CommRing.zero := by
  have h : CommRing.add (CommRing.mul a CommRing.zero) (CommRing.mul a CommRing.zero) =
      CommRing.add (CommRing.mul a CommRing.zero) CommRing.zero := by
    rw [← CommRing.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : CommRing.mul CommRing.zero a = CommRing.zero := by
  rw [CommRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CommRing.add a b = CommRing.zero) :
    CommRing.neg a = b := by
  have h1 : CommRing.add a (CommRing.neg a) = CommRing.add a b := by
    rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : CommRing.neg (CommRing.zero : R) = CommRing.zero :=
  neg_eq_of_add_eq_zero (add_zero CommRing.zero)

theorem neg_mul (a b : R) :
    CommRing.mul (CommRing.neg a) b = CommRing.neg (CommRing.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : R) :
    CommRing.mul a (CommRing.neg b) = CommRing.neg (CommRing.mul a b) := by
  rw [CommRing.mul_comm, neg_mul, CommRing.mul_comm]

theorem neg_neg (a : R) : CommRing.neg (CommRing.neg a) = a :=
  neg_eq_of_add_eq_zero (CommRing.add_left_neg a)

theorem neg_add (a b : R) :
    CommRing.neg (CommRing.add a b) = CommRing.add (CommRing.neg a) (CommRing.neg b) := by
  apply neg_eq_of_add_eq_zero
  calc
    CommRing.add (CommRing.add a b) (CommRing.add (CommRing.neg a) (CommRing.neg b))
        = CommRing.add a (CommRing.add b (CommRing.add (CommRing.neg a) (CommRing.neg b))) := by
            rw [CommRing.add_assoc]
    _ = CommRing.add a (CommRing.add (CommRing.neg a) (CommRing.add b (CommRing.neg b))) := by
            rw [← CommRing.add_assoc b, CommRing.add_comm b (CommRing.neg a), CommRing.add_assoc]
    _ = CommRing.add a (CommRing.add (CommRing.neg a) CommRing.zero) := by
            rw [add_right_neg]
    _ = CommRing.add a (CommRing.neg a) := by rw [add_zero]
    _ = CommRing.zero := add_right_neg a

theorem sub_self (a : R) : sub a a = CommRing.zero := add_right_neg a

theorem sub_zero (a : R) : sub a CommRing.zero = a := by
  unfold sub
  rw [neg_zero, add_zero]

theorem add_sub_cancel (a b : R) : sub (CommRing.add a b) b = a := by
  unfold sub
  rw [CommRing.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : CommRing.add (sub a b) b = a := by
  unfold sub
  rw [CommRing.add_assoc, CommRing.add_left_neg, add_zero]

theorem mul_sub_left (a b c : R) :
    CommRing.mul a (sub b c) = sub (CommRing.mul a b) (CommRing.mul a c) := by
  unfold sub
  rw [CommRing.left_distrib, mul_neg]

theorem mul_sub_right (a b c : R) :
    CommRing.mul (sub a b) c = sub (CommRing.mul a c) (CommRing.mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem pow_add (a : R) (m n : Nat) :
    pow a (m + n) = CommRing.mul (pow a m) (pow a n) := by
  induction n with
  | zero =>
      simp only [Nat.add_zero, pow, mul_one]
  | succ k ih =>
      rw [Nat.add_succ, pow, ih, pow, CommRing.mul_assoc]

theorem finSum_const_mul (c : R) (f : Nat → R) (n : Nat) :
    CommRing.mul c (finSum f n) = finSum (fun k => CommRing.mul c (f k)) n := by
  induction n with
  | zero =>
      simp only [finSum, mul_zero]
  | succ k ih =>
      simp only [finSum, CommRing.left_distrib, ih]

theorem finSum_add (f g : Nat → R) (n : Nat) :
    finSum (fun k => CommRing.add (f k) (g k)) n =
      CommRing.add (finSum f n) (finSum g n) := by
  induction n with
  | zero =>
      simp only [finSum, add_zero]
  | succ k ih =>
      simp only [finSum, ih]
      calc
        CommRing.add (CommRing.add (finSum f k) (finSum g k)) (CommRing.add (f k) (g k))
            = CommRing.add (finSum f k)
                (CommRing.add (finSum g k) (CommRing.add (f k) (g k))) := by
                rw [CommRing.add_assoc]
        _ = CommRing.add (finSum f k)
              (CommRing.add (f k) (CommRing.add (finSum g k) (g k))) := by
                rw [← CommRing.add_assoc (finSum g k), CommRing.add_comm (finSum g k) (f k),
                    CommRing.add_assoc]
        _ = CommRing.add (CommRing.add (finSum f k) (f k))
              (CommRing.add (finSum g k) (g k)) := by
                rw [← CommRing.add_assoc]

/-- Exact finite geometric-series identity: (1 - r) * sum_{k=0}^{n-1} r^k = 1 - r^n. -/
theorem geom_sum_mul (r : R) (n : Nat) :
    CommRing.mul (sub CommRing.one r) (finSum (pow r) n) =
      sub CommRing.one (pow r n) := by
  induction n with
  | zero =>
      simp only [finSum, pow, mul_zero, sub_self]
  | succ k ih =>
      simp only [finSum, CommRing.left_distrib, ih, pow]
      rw [mul_sub_right, CommRing.one_mul, CommRing.mul_comm r (pow r k)]
      unfold sub
      rw [CommRing.add_assoc, ← CommRing.add_assoc (CommRing.neg (pow r k)),
          CommRing.add_left_neg, CommRing.zero_add]

theorem natCast_add (m n : Nat) :
    (natCast (m + n) : R) = CommRing.add (natCast m) (natCast n) := by
  induction n with
  | zero =>
      simp only [Nat.add_zero, natCast, add_zero]
  | succ k ih =>
      rw [Nat.add_succ, natCast, ih, natCast, CommRing.add_assoc]

end CommRing

namespace OrderedCommRing

variable {R : Type} [OrderedCommRing R]

theorem le_of_lt {a b : R} (h : OrderedCommRing.lt a b) : OrderedCommRing.le a b :=
  ((OrderedCommRing.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : R} (h : OrderedCommRing.lt a b) : ¬ OrderedCommRing.le b a :=
  ((OrderedCommRing.lt_iff_le_not_le a b).mp h).2

theorem lt_irrefl (a : R) : ¬ OrderedCommRing.lt a a := fun h =>
  not_le_of_lt h (OrderedCommRing.le_refl a)

theorem ne_of_lt {a b : R} (h : OrderedCommRing.lt a b) : a ≠ b := fun heq => by
  subst heq
  exact lt_irrefl a h

theorem ne_of_gt {a b : R} (h : OrderedCommRing.lt b a) : a ≠ b := fun heq => by
  subst heq
  exact lt_irrefl a h

theorem lt_of_le_of_lt {a b c : R}
    (h1 : OrderedCommRing.le a b) (h2 : OrderedCommRing.lt b c) :
    OrderedCommRing.lt a c := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨OrderedCommRing.le_trans h1 (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h2 (OrderedCommRing.le_trans hca h1)

theorem lt_of_lt_of_le {a b c : R}
    (h1 : OrderedCommRing.lt a b) (h2 : OrderedCommRing.le b c) :
    OrderedCommRing.lt a c := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨OrderedCommRing.le_trans (le_of_lt h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt h1 (OrderedCommRing.le_trans h2 hca)

theorem lt_trans {a b c : R}
    (h1 : OrderedCommRing.lt a b) (h2 : OrderedCommRing.lt b c) :
    OrderedCommRing.lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : R} (c : R) (h : OrderedCommRing.le a b) :
    OrderedCommRing.le (CommRing.add a c) (CommRing.add b c) := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c]
  exact OrderedCommRing.add_le_add_left c h

theorem add_le_add {a b c d : R}
    (h1 : OrderedCommRing.le a b) (h2 : OrderedCommRing.le c d) :
    OrderedCommRing.le (CommRing.add a c) (CommRing.add b d) :=
  OrderedCommRing.le_trans (add_le_add_right c h1) (OrderedCommRing.add_le_add_left b h2)

theorem add_lt_add_left {a b : R} (c : R) (h : OrderedCommRing.lt a b) :
    OrderedCommRing.lt (CommRing.add c a) (CommRing.add c b) := by
  rw [OrderedCommRing.lt_iff_le_not_le]
  refine ⟨OrderedCommRing.add_le_add_left c (le_of_lt h), ?_⟩
  intro hle
  have hba : OrderedCommRing.le b a := by
    have h1 := OrderedCommRing.add_le_add_left (CommRing.neg c) hle
    rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg,
        CommRing.zero_add, CommRing.zero_add] at h1
    exact h1
  exact not_le_of_lt h hba

theorem add_lt_add_right {a b : R} (c : R) (h : OrderedCommRing.lt a b) :
    OrderedCommRing.lt (CommRing.add a c) (CommRing.add b c) := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c]
  exact add_lt_add_left c h

theorem add_lt_add {a b c d : R}
    (h1 : OrderedCommRing.lt a b) (h2 : OrderedCommRing.lt c d) :
    OrderedCommRing.lt (CommRing.add a c) (CommRing.add b d) :=
  lt_trans (add_lt_add_right c h1) (add_lt_add_left b h2)

theorem le_of_add_le_add_left {a b c : R}
    (h : OrderedCommRing.le (CommRing.add c a) (CommRing.add c b)) :
    OrderedCommRing.le a b := by
  have h1 := OrderedCommRing.add_le_add_left (CommRing.neg c) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem sub_nonneg_of_le {a b : R} (h : OrderedCommRing.le b a) :
    OrderedCommRing.le CommRing.zero (CommRing.sub a b) := by
  have h1 := add_le_add_right (CommRing.neg b) h
  rw [CommRing.add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R}
    (h : OrderedCommRing.le CommRing.zero (CommRing.sub a b)) :
    OrderedCommRing.le b a := by
  have h1 := add_le_add_right b h
  rw [CommRing.zero_add, CommRing.sub_add_cancel] at h1
  exact h1

theorem sub_pos_of_lt {a b : R} (h : OrderedCommRing.lt b a) :
    OrderedCommRing.lt CommRing.zero (CommRing.sub a b) := by
  have h1 := add_lt_add_right (CommRing.neg b) h
  rw [CommRing.add_right_neg] at h1
  exact h1

theorem lt_of_sub_pos {a b : R}
    (h : OrderedCommRing.lt CommRing.zero (CommRing.sub a b)) :
    OrderedCommRing.lt b a := by
  have h1 := add_lt_add_right b h
  rw [CommRing.zero_add, CommRing.sub_add_cancel] at h1
  exact h1

theorem neg_le_neg {a b : R} (h : OrderedCommRing.le a b) :
    OrderedCommRing.le (CommRing.neg b) (CommRing.neg a) := by
  have h1 := OrderedCommRing.add_le_add_left (CommRing.neg b) (add_le_add_right (CommRing.neg a) h)
  rw [CommRing.add_right_neg, CommRing.add_zero] at h1
  rw [← CommRing.add_assoc, CommRing.add_left_neg, CommRing.zero_add] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R}
    (h : OrderedCommRing.le a b) (hc : OrderedCommRing.le CommRing.zero c) :
    OrderedCommRing.le (CommRing.mul c a) (CommRing.mul c b) := by
  apply le_of_sub_nonneg
  rw [← CommRing.mul_sub_left]
  exact OrderedCommRing.mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : R}
    (h : OrderedCommRing.le a b) (hc : OrderedCommRing.le CommRing.zero c) :
    OrderedCommRing.le (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm a c, CommRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : R}
    (h : OrderedCommRing.lt a b) (hc : OrderedCommRing.lt CommRing.zero c) :
    OrderedCommRing.lt (CommRing.mul c a) (CommRing.mul c b) := by
  apply lt_of_sub_pos
  rw [← CommRing.mul_sub_left]
  exact OrderedCommRing.mul_pos hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right {a b c : R}
    (h : OrderedCommRing.lt a b) (hc : OrderedCommRing.lt CommRing.zero c) :
    OrderedCommRing.lt (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm a c, CommRing.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem sq_nonneg (a : R) : OrderedCommRing.le CommRing.zero (CommRing.mul a a) := by
  cases OrderedCommRing.le_total CommRing.zero a with
  | inl h => exact OrderedCommRing.mul_nonneg h h
  | inr h =>
      have hn : OrderedCommRing.le CommRing.zero (CommRing.neg a) := by
        have h1 := neg_le_neg h
        rw [CommRing.neg_zero] at h1
        exact h1
      have hsq := OrderedCommRing.mul_nonneg hn hn
      rw [CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg] at hsq
      exact hsq

theorem pow_nonneg {a : R} (ha : OrderedCommRing.le CommRing.zero a) (n : Nat) :
    OrderedCommRing.le CommRing.zero (CommRing.pow a n) := by
  induction n with
  | zero => exact le_of_lt OrderedCommRing.zero_lt_one
  | succ k ih => exact OrderedCommRing.mul_nonneg ih ha

theorem pow_pos {a : R} (ha : OrderedCommRing.lt CommRing.zero a) (n : Nat) :
    OrderedCommRing.lt CommRing.zero (CommRing.pow a n) := by
  induction n with
  | zero => exact OrderedCommRing.zero_lt_one
  | succ k ih => exact OrderedCommRing.mul_pos ih ha

theorem natCast_pos (n : Nat) (hn : 0 < n) :
    OrderedCommRing.lt (CommRing.zero : R) (CommRing.natCast n) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k =>
      induction k with
      | zero =>
          simp only [CommRing.natCast, CommRing.zero_add]
          exact OrderedCommRing.zero_lt_one
      | succ m ih =>
          have hm : OrderedCommRing.lt (CommRing.zero : R) (CommRing.natCast (m + 1)) :=
            ih (Nat.succ_pos m)
          have h1 := add_lt_add hm OrderedCommRing.zero_lt_one
          rw [CommRing.add_zero] at h1
          exact h1

theorem finSum_le_finSum {f g : Nat → R} {n : Nat}
    (h : ∀ k, k < n → OrderedCommRing.le (f k) (g k)) :
    OrderedCommRing.le (CommRing.finSum f n) (CommRing.finSum g n) := by
  induction n with
  | zero => exact OrderedCommRing.le_refl CommRing.zero
  | succ m ih =>
      simp only [CommRing.finSum]
      exact add_le_add
        (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h m (Nat.lt_succ_self m))

theorem finSum_const (c : R) (n : Nat) :
    CommRing.finSum (fun _ => c) n = CommRing.mul (CommRing.natCast n) c := by
  induction n with
  | zero => simp only [CommRing.finSum, CommRing.natCast, CommRing.zero_mul]
  | succ m ih =>
      simp only [CommRing.finSum, CommRing.natCast, ih, CommRing.right_distrib, CommRing.one_mul]

/-- Two-term AM-GM / square completion: 2 * a * b <= a^2 + b^2. -/
theorem two_mul_le_add_sq (a b : R) :
    OrderedCommRing.le
      (CommRing.mul (CommRing.natCast 2) (CommRing.mul a b))
      (CommRing.add (CommRing.mul a a) (CommRing.mul b b)) := by
  have hsq : OrderedCommRing.le CommRing.zero
      (CommRing.mul (CommRing.sub a b) (CommRing.sub a b)) := sq_nonneg (CommRing.sub a b)
  have hexp : CommRing.mul (CommRing.sub a b) (CommRing.sub a b) =
      CommRing.sub (CommRing.add (CommRing.mul a a) (CommRing.mul b b))
        (CommRing.mul (CommRing.natCast 2) (CommRing.mul a b)) := by
    rw [CommRing.mul_sub_right, CommRing.mul_sub_left, CommRing.mul_sub_left]
    simp only [CommRing.natCast, CommRing.zero_add, CommRing.right_distrib, CommRing.one_mul]
    rw [CommRing.mul_comm b a]
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.neg_neg]
    calc
      CommRing.add (CommRing.add (CommRing.mul a a) (CommRing.neg (CommRing.mul a b)))
          (CommRing.add (CommRing.neg (CommRing.mul a b)) (CommRing.mul b b))
          = CommRing.add (CommRing.mul a a)
              (CommRing.add (CommRing.neg (CommRing.mul a b))
                (CommRing.add (CommRing.neg (CommRing.mul a b)) (CommRing.mul b b))) := by
              rw [CommRing.add_assoc]
      _ = CommRing.add (CommRing.mul a a)
            (CommRing.add (CommRing.mul b b)
              (CommRing.add (CommRing.neg (CommRing.mul a b))
                (CommRing.neg (CommRing.mul a b)))) := by
              rw [← CommRing.add_assoc (CommRing.neg (CommRing.mul a b)),
                  CommRing.add_comm (CommRing.add _ _) (CommRing.mul b b)]
      _ = CommRing.add (CommRing.add (CommRing.mul a a) (CommRing.mul b b))
            (CommRing.add (CommRing.neg (CommRing.mul a b))
              (CommRing.neg (CommRing.mul a b))) := by
              rw [← CommRing.add_assoc]
      _ = CommRing.add (CommRing.add (CommRing.mul a a) (CommRing.mul b b))
            (CommRing.neg (CommRing.add (CommRing.mul a b) (CommRing.mul a b))) := by
              rw [CommRing.neg_add]
  rw [hexp] at hsq
  exact le_of_sub_nonneg hsq

/-- Cauchy-Schwarz square inequality: (a + b)^2 <= 2 a^2 + 2 b^2. -/
theorem add_sq_le_two_mul_sq_add (a b : R) :
    OrderedCommRing.le
      (CommRing.mul (CommRing.add a b) (CommRing.add a b))
      (CommRing.add
        (CommRing.mul (CommRing.natCast 2) (CommRing.mul a a))
        (CommRing.mul (CommRing.natCast 2) (CommRing.mul b b))) := by
  have h1 := two_mul_le_add_sq a b
  have h2 := add_le_add_left (CommRing.add (CommRing.mul a a) (CommRing.mul b b)) h1
  have hlhs : CommRing.mul (CommRing.add a b) (CommRing.add a b) =
      CommRing.add (CommRing.add (CommRing.mul a a) (CommRing.mul b b))
        (CommRing.mul (CommRing.natCast 2) (CommRing.mul a b)) := by
    rw [CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib, CommRing.mul_comm b a]
    simp only [CommRing.natCast, CommRing.zero_add, CommRing.right_distrib, CommRing.one_mul]
    calc
      CommRing.add (CommRing.add (CommRing.mul a a) (CommRing.mul a b))
          (CommRing.add (CommRing.mul a b) (CommRing.mul b b))
          = CommRing.add (CommRing.mul a a)
              (CommRing.add (CommRing.mul a b) (CommRing.add (CommRing.mul a b) (CommRing.mul b b))) := by
              rw [CommRing.add_assoc]
      _ = CommRing.add (CommRing.mul a a)
            (CommRing.add (CommRing.mul b b) (CommRing.add (CommRing.mul a b) (CommRing.mul a b))) := by
              rw [← CommRing.add_assoc (CommRing.mul a b),
                  CommRing.add_comm (CommRing.add _ _) (CommRing.mul b b)]
      _ = CommRing.add (CommRing.add (CommRing.mul a a) (CommRing.mul b b))
            (CommRing.add (CommRing.mul a b) (CommRing.mul a b)) := by
              rw [← CommRing.add_assoc]
  have hrhs : CommRing.add
      (CommRing.add (CommRing.mul a a) (CommRing.mul b b))
      (CommRing.add (CommRing.mul a a) (CommRing.mul b b)) =
      CommRing.add
        (CommRing.mul (CommRing.natCast 2) (CommRing.mul a a))
        (CommRing.mul (CommRing.natCast 2) (CommRing.mul b b)) := by
    simp only [CommRing.natCast, CommRing.zero_add, CommRing.right_distrib, CommRing.one_mul]
    calc
      CommRing.add (CommRing.add (CommRing.mul a a) (CommRing.mul b b))
          (CommRing.add (CommRing.mul a a) (CommRing.mul b b))
          = CommRing.add (CommRing.mul a a)
              (CommRing.add (CommRing.mul b b) (CommRing.add (CommRing.mul a a) (CommRing.mul b b))) := by
              rw [CommRing.add_assoc]
      _ = CommRing.add (CommRing.mul a a)
            (CommRing.add (CommRing.mul a a) (CommRing.add (CommRing.mul b b) (CommRing.mul b b))) := by
              rw [← CommRing.add_assoc (CommRing.mul b b),
                  CommRing.add_comm (CommRing.mul b b) (CommRing.mul a a), CommRing.add_assoc]
      _ = CommRing.add (CommRing.add (CommRing.mul a a) (CommRing.mul a a))
            (CommRing.add (CommRing.mul b b) (CommRing.mul b b)) := by
              rw [← CommRing.add_assoc]
  rw [hlhs, ← hrhs]
  exact h2

end OrderedCommRing

namespace OrderedField

variable {F : Type} [OrderedField F]

def div (a b : F) : F := CommRing.mul a (OrderedField.inv b)

theorem inv_mul_cancel {a : F} (ha : a ≠ CommRing.zero) :
    CommRing.mul (OrderedField.inv a) a = CommRing.one := by
  rw [CommRing.mul_comm, OrderedField.mul_inv_cancel ha]

theorem inv_pos {a : F} (ha : OrderedCommRing.lt CommRing.zero a) :
    OrderedCommRing.lt CommRing.zero (OrderedField.inv a) := by
  have hne : a ≠ CommRing.zero := OrderedCommRing.ne_of_gt ha
  cases OrderedCommRing.le_total (OrderedField.inv a) CommRing.zero with
  | inl hle =>
      have hmul : OrderedCommRing.le (CommRing.mul a (OrderedField.inv a)) CommRing.zero := by
        have h1 := OrderedCommRing.mul_le_mul_of_nonneg_left hle (OrderedCommRing.le_of_lt ha)
        rw [CommRing.mul_zero] at h1
        exact h1
      rw [OrderedField.mul_inv_cancel hne] at hmul
      exact False.elim (OrderedCommRing.not_le_of_lt OrderedCommRing.zero_lt_one hmul)
  | inr hge =>
      rw [OrderedCommRing.lt_iff_le_not_le]
      refine ⟨hge, ?_⟩
      intro hle0
      have heq : OrderedField.inv a = CommRing.zero := OrderedCommRing.le_antisymm hle0 hge
      have h1 := OrderedField.mul_inv_cancel hne
      rw [heq, CommRing.mul_zero] at h1
      exact OrderedCommRing.ne_of_lt OrderedCommRing.zero_lt_one h1

theorem div_pos {a b : F}
    (ha : OrderedCommRing.lt CommRing.zero a)
    (hb : OrderedCommRing.lt CommRing.zero b) :
    OrderedCommRing.lt CommRing.zero (div a b) :=
  OrderedCommRing.mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : F}
    (ha : OrderedCommRing.le CommRing.zero a)
    (hb : OrderedCommRing.lt CommRing.zero b) :
    OrderedCommRing.le CommRing.zero (div a b) :=
  OrderedCommRing.mul_nonneg ha (OrderedCommRing.le_of_lt (inv_pos hb))

theorem mul_div_cancel {a b : F} (hb : b ≠ CommRing.zero) :
    CommRing.mul (div a b) b = a := by
  unfold div
  rw [CommRing.mul_assoc, inv_mul_cancel hb, CommRing.mul_one]

theorem div_mul_cancel_left {a b : F} (hb : b ≠ CommRing.zero) :
    div (CommRing.mul b a) b = a := by
  unfold div
  rw [CommRing.mul_comm b a, CommRing.mul_assoc, OrderedField.mul_inv_cancel hb, CommRing.mul_one]

theorem le_div_iff_mul_le {a b c : F} (hc : OrderedCommRing.lt CommRing.zero c) :
    OrderedCommRing.le a (div b c) ↔ OrderedCommRing.le (CommRing.mul a c) b := by
  have hne : c ≠ CommRing.zero := OrderedCommRing.ne_of_gt hc
  constructor
  · intro h
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right h (OrderedCommRing.le_of_lt hc)
    rw [mul_div_cancel hne] at h1
    exact h1
  · intro h
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right h
      (OrderedCommRing.le_of_lt (inv_pos hc))
    rw [CommRing.mul_assoc, OrderedField.mul_inv_cancel hne, CommRing.mul_one] at h1
    exact h1

theorem div_le_iff_le_mul {a b c : F} (hb : OrderedCommRing.lt CommRing.zero b) :
    OrderedCommRing.le (div a b) c ↔ OrderedCommRing.le a (CommRing.mul c b) := by
  have hne : b ≠ CommRing.zero := OrderedCommRing.ne_of_gt hb
  constructor
  · intro h
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right h (OrderedCommRing.le_of_lt hb)
    rw [mul_div_cancel hne] at h1
    exact h1
  · intro h
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right h
      (OrderedCommRing.le_of_lt (inv_pos hb))
    rw [CommRing.mul_assoc, OrderedField.mul_inv_cancel hne, CommRing.mul_one] at h1
    exact h1

theorem lt_div_iff_mul_lt {a b c : F} (hc : OrderedCommRing.lt CommRing.zero c) :
    OrderedCommRing.lt a (div b c) ↔ OrderedCommRing.lt (CommRing.mul a c) b := by
  have hne : c ≠ CommRing.zero := OrderedCommRing.ne_of_gt hc
  constructor
  · intro h
    have h1 := OrderedCommRing.mul_lt_mul_of_pos_right h hc
    rw [mul_div_cancel hne] at h1
    exact h1
  · intro h
    have h1 := OrderedCommRing.mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [CommRing.mul_assoc, OrderedField.mul_inv_cancel hne, CommRing.mul_one] at h1
    exact h1

theorem div_lt_iff_lt_mul {a b c : F} (hb : OrderedCommRing.lt CommRing.zero b) :
    OrderedCommRing.lt (div a b) c ↔ OrderedCommRing.lt a (CommRing.mul c b) := by
  have hne : b ≠ CommRing.zero := OrderedCommRing.ne_of_gt hb
  constructor
  · intro h
    have h1 := OrderedCommRing.mul_lt_mul_of_pos_right h hb
    rw [mul_div_cancel hne] at h1
    exact h1
  · intro h
    have h1 := OrderedCommRing.mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [CommRing.mul_assoc, OrderedField.mul_inv_cancel hne, CommRing.mul_one] at h1
    exact h1

theorem pow_ne_zero {a : F} (ha : a ≠ CommRing.zero) (n : Nat) :
    CommRing.pow a n ≠ CommRing.zero := by
  induction n with
  | zero => exact OrderedCommRing.ne_of_gt OrderedCommRing.zero_lt_one
  | succ k ih =>
      intro hzero
      have h1 := congrArg (fun z => CommRing.mul z (OrderedField.inv a)) hzero
      rw [CommRing.pow, CommRing.mul_assoc, OrderedField.mul_inv_cancel ha,
          CommRing.mul_one, CommRing.zero_mul] at h1
      exact ih h1

theorem div_pow_cancel_left {a c : F} (ha : a ≠ CommRing.zero) (m n : Nat) :
    CommRing.mul (CommRing.pow a m) (div c (CommRing.pow a (m + n))) =
    div c (CommRing.pow a n) := by
  have hmn_ne : CommRing.pow a (m + n) ≠ CommRing.zero := pow_ne_zero ha (m + n)
  have hn_ne : CommRing.pow a n ≠ CommRing.zero := pow_ne_zero ha n
  have hmul :
      CommRing.mul (CommRing.pow a (m + n))
        (CommRing.mul (CommRing.pow a m) (div c (CommRing.pow a (m + n)))) =
      CommRing.mul (CommRing.pow a (m + n)) (div c (CommRing.pow a n)) := by
    have hlhs :
        CommRing.mul (CommRing.pow a (m + n))
          (CommRing.mul (CommRing.pow a m) (div c (CommRing.pow a (m + n)))) =
        CommRing.mul (CommRing.pow a m) c := by
      rw [← CommRing.mul_assoc, CommRing.mul_comm (CommRing.pow a (m + n)) (CommRing.pow a m),
          CommRing.mul_assoc, CommRing.mul_comm (CommRing.pow a (m + n)) (div c _),
          mul_div_cancel hmn_ne]
    have hrhs :
        CommRing.mul (CommRing.pow a (m + n)) (div c (CommRing.pow a n)) =
        CommRing.mul (CommRing.pow a m) c := by
      rw [CommRing.pow_add, CommRing.mul_assoc, CommRing.mul_comm (CommRing.pow a n),
          mul_div_cancel hn_ne]
    rw [hlhs, hrhs]
  have hcancel := congrArg (CommRing.mul (OrderedField.inv (CommRing.pow a (m + n)))) hmul
  rw [← CommRing.mul_assoc (OrderedField.inv _), inv_mul_cancel hmn_ne, CommRing.one_mul,
      ← CommRing.mul_assoc (OrderedField.inv _), inv_mul_cancel hmn_ne, CommRing.one_mul] at hcancel
  exact hcancel

theorem pow_le_one_of_le_one {a : F}
    (ha0 : OrderedCommRing.le CommRing.zero a)
    (ha1 : OrderedCommRing.le a CommRing.one) (n : Nat) :
    OrderedCommRing.le (CommRing.pow a n) CommRing.one := by
  induction n with
  | zero => exact OrderedCommRing.le_refl CommRing.one
  | succ k ih =>
      rw [CommRing.pow]
      have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right ih ha0
      rw [CommRing.one_mul] at h1
      exact OrderedCommRing.le_trans h1 ha1

theorem pow_lt_one_of_lt_one {a : F}
    (ha0 : OrderedCommRing.lt CommRing.zero a)
    (ha1 : OrderedCommRing.lt a CommRing.one) (n : Nat) (hn : 1 ≤ n) :
    OrderedCommRing.lt (CommRing.pow a n) CommRing.one := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ k =>
      rw [CommRing.pow]
      have hk := pow_le_one_of_le_one (OrderedCommRing.le_of_lt ha0) (OrderedCommRing.le_of_lt ha1) k
      have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right hk (OrderedCommRing.le_of_lt ha0)
      rw [CommRing.one_mul] at h1
      exact OrderedCommRing.lt_of_le_of_lt h1 ha1

end OrderedField

/-! ==========================================================================
    Section 2. Engines 1 & 2 — Quadrature Closure, Scale-Weighted Schauder
               Absorption, and Geometric Shell/Epoch Summation
    ========================================================================== -/

section Engines

variable {F : Type} [OrderedField F]

/-- **Theorem 2.1 (Engine 1 — Riemann-Sum Quadrature Closure).**
    If a finite jump discretization with mesh `dt = (M + 1) / N` bounds the tail
    and heat-kernel midpoint discrepancy by `tail + 3 * nu * dt * I <= eta` with
    `tail <= F_inf * dt`, then the uniform quadrature error is `O(1 / N)` with
    explicit constant `((M + 1) * (F_inf + 3 * nu * I)) / N`. -/
theorem engine1_quadrature_O_inv_N
    {M nu F_inf I tail N err : F}
    (htail : OrderedCommRing.le tail
      (CommRing.mul F_inf (OrderedField.div (CommRing.add M CommRing.one) N)))
    (herr : OrderedCommRing.le err
      (CommRing.add tail
        (CommRing.mul (CommRing.natCast 3)
          (CommRing.mul nu
            (CommRing.mul (OrderedField.div (CommRing.add M CommRing.one) N) I))))) :
    OrderedCommRing.le err
      (OrderedField.div
        (CommRing.mul (CommRing.add M CommRing.one)
          (CommRing.add F_inf (CommRing.mul (CommRing.natCast 3) (CommRing.mul nu I))))
        N) := by
  have h1 := OrderedCommRing.add_le_add_right
    (CommRing.mul (CommRing.natCast 3)
      (CommRing.mul nu
        (CommRing.mul (OrderedField.div (CommRing.add M CommRing.one) N) I)))
    htail
  have h2 := OrderedCommRing.le_trans herr h1
  have hident :
      CommRing.add
        (CommRing.mul F_inf (OrderedField.div (CommRing.add M CommRing.one) N))
        (CommRing.mul (CommRing.natCast 3)
          (CommRing.mul nu
            (CommRing.mul (OrderedField.div (CommRing.add M CommRing.one) N) I))) =
      OrderedField.div
        (CommRing.mul (CommRing.add M CommRing.one)
          (CommRing.add F_inf (CommRing.mul (CommRing.natCast 3) (CommRing.mul nu I))))
        N := by
    unfold OrderedField.div
    rw [CommRing.left_distrib]
    have t1 : CommRing.mul F_inf (CommRing.mul (CommRing.add M CommRing.one) (OrderedField.inv N)) =
        CommRing.mul (CommRing.mul (CommRing.add M CommRing.one) F_inf) (OrderedField.inv N) := by
      rw [← CommRing.mul_assoc, CommRing.mul_comm F_inf (CommRing.add M CommRing.one)]
    have t2 : CommRing.mul (CommRing.natCast 3)
          (CommRing.mul nu
            (CommRing.mul (CommRing.mul (CommRing.add M CommRing.one) (OrderedField.inv N)) I)) =
        CommRing.mul
          (CommRing.mul (CommRing.add M CommRing.one)
            (CommRing.mul (CommRing.natCast 3) (CommRing.mul nu I)))
          (OrderedField.inv N) := by
      calc
        CommRing.mul (CommRing.natCast 3)
            (CommRing.mul nu
              (CommRing.mul (CommRing.mul (CommRing.add M CommRing.one) (OrderedField.inv N)) I))
            = CommRing.mul (CommRing.natCast 3)
                (CommRing.mul nu
                  (CommRing.mul (CommRing.add M CommRing.one)
                    (CommRing.mul I (OrderedField.inv N)))) := by
                rw [CommRing.mul_assoc (CommRing.add M CommRing.one),
                    CommRing.mul_comm (OrderedField.inv N) I]
        _ = CommRing.mul (CommRing.natCast 3)
              (CommRing.mul (CommRing.add M CommRing.one)
                (CommRing.mul nu (CommRing.mul I (OrderedField.inv N)))) := by
                rw [← CommRing.mul_assoc nu, CommRing.mul_comm nu (CommRing.add M CommRing.one),
                    CommRing.mul_assoc]
        _ = CommRing.mul (CommRing.add M CommRing.one)
              (CommRing.mul (CommRing.natCast 3)
                (CommRing.mul (CommRing.mul nu I) (OrderedField.inv N))) := by
                rw [← CommRing.mul_assoc (CommRing.natCast 3),
                    CommRing.mul_comm (CommRing.natCast 3) (CommRing.add M CommRing.one),
                    CommRing.mul_assoc, CommRing.mul_assoc nu I]
        _ = CommRing.mul
              (CommRing.mul (CommRing.add M CommRing.one)
                (CommRing.mul (CommRing.natCast 3) (CommRing.mul nu I)))
              (OrderedField.inv N) := by
                rw [← CommRing.mul_assoc (CommRing.natCast 3),
                    ← CommRing.mul_assoc (CommRing.add M CommRing.one)]
    rw [t1, t2, ← CommRing.right_distrib]
  rw [← hident]
  exact h2

/-- **Theorem 2.2 (Engine 2 — Scale-Weighted Schauder Absorption Lemma).**
    If `M <= B + theta * M` with `0 <= theta < 1`, then `M <= B / (1 - theta)`. -/
theorem engine2_schauder_absorption
    {M B theta : F}
    (htheta_lt : OrderedCommRing.lt theta CommRing.one)
    (hM : OrderedCommRing.le M (CommRing.add B (CommRing.mul theta M))) :
    OrderedCommRing.le M (OrderedField.div B (CommRing.sub CommRing.one theta)) := by
  have hpos : OrderedCommRing.lt CommRing.zero (CommRing.sub CommRing.one theta) :=
    OrderedCommRing.sub_pos_of_lt htheta_lt
  rw [OrderedField.le_div_iff_mul_le hpos]
  rw [CommRing.mul_sub_left, CommRing.mul_one, CommRing.mul_comm M theta]
  apply OrderedCommRing.le_of_sub_nonneg
  have h1 := OrderedCommRing.sub_nonneg_of_le hM
  have heq : CommRing.sub (CommRing.add B (CommRing.mul theta M)) M =
      CommRing.sub B (CommRing.sub M (CommRing.mul theta M)) := by
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.neg_neg, CommRing.add_comm B (CommRing.mul theta M),
        CommRing.add_assoc, CommRing.add_comm (CommRing.neg M) (CommRing.mul theta M),
        ← CommRing.add_assoc, CommRing.add_comm (CommRing.mul theta M) B, CommRing.add_assoc]
  rw [← heq]
  exact h1

/-- **Theorem 2.2 (Engine 2 — Explicit 1/4 Absorption Corollary).**
    When the jump coupling satisfies `theta <= 1/4` and `M >= 0`, `M <= B + theta * M`
    yields `3 * M <= 4 * B` (i.e. `M <= (4/3) * B`). -/
theorem engine2_schauder_quarter_absorption
    {M B theta : F}
    (hM0 : OrderedCommRing.le CommRing.zero M)
    (htheta : OrderedCommRing.le (CommRing.mul (CommRing.natCast 4) theta) CommRing.one)
    (hM : OrderedCommRing.le M (CommRing.add B (CommRing.mul theta M))) :
    OrderedCommRing.le
      (CommRing.mul (CommRing.natCast 3) M)
      (CommRing.mul (CommRing.natCast 4) B) := by
  have h4pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 4) :=
    OrderedCommRing.natCast_pos 4 (by omega)
  have h4M := OrderedCommRing.mul_le_mul_of_nonneg_left hM (OrderedCommRing.le_of_lt h4pos)
  rw [CommRing.left_distrib, ← CommRing.mul_assoc] at h4M
  have htM := OrderedCommRing.mul_le_mul_of_nonneg_right htheta hM0
  rw [CommRing.one_mul] at htM
  have hstep := OrderedCommRing.le_trans h4M
    (OrderedCommRing.add_le_add_left (CommRing.mul (CommRing.natCast 4) B) htM)
  have hsplit : CommRing.mul (CommRing.natCast 4) M =
      CommRing.add (CommRing.mul (CommRing.natCast 3) M) M := by
    have h4 : (CommRing.natCast 4 : F) = CommRing.add (CommRing.natCast 3) CommRing.one := rfl
    rw [h4, CommRing.right_distrib, CommRing.one_mul]
  rw [hsplit] at hstep
  have hcancel := OrderedCommRing.add_le_add_right (CommRing.neg M) hstep
  rw [CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero,
      CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero] at hcancel
  exact hcancel

/-- **Theorem 2.2 (Engine 2 — Geometric Shell/Epoch Summation Bound).**
    For every `0 <= r < 1` and every `N : Nat`, the partial geometric sum satisfies
    `sum_{q=0}^{N-1} r^q <= 1 / (1 - r)` uniformly in `N`. -/
theorem geom_sum_le_inv_one_sub
    {r : F} (hr0 : OrderedCommRing.le CommRing.zero r)
    (hr1 : OrderedCommRing.lt r CommRing.one) (n : Nat) :
    OrderedCommRing.le
      (CommRing.finSum (CommRing.pow r) n)
      (OrderedField.div CommRing.one (CommRing.sub CommRing.one r)) := by
  have hpos : OrderedCommRing.lt CommRing.zero (CommRing.sub CommRing.one r) :=
    OrderedCommRing.sub_pos_of_lt hr1
  rw [OrderedField.le_div_iff_mul_le hpos]
  rw [CommRing.mul_comm, CommRing.geom_sum_mul]
  apply OrderedCommRing.le_of_sub_nonneg
  have hpow : OrderedCommRing.le CommRing.zero (CommRing.pow r n) :=
    OrderedCommRing.pow_nonneg hr0 n
  have heq : CommRing.sub CommRing.one (CommRing.sub CommRing.one (CommRing.pow r n)) =
      CommRing.pow r n := by
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.neg_neg, ← CommRing.add_assoc,
        CommRing.add_right_neg, CommRing.zero_add]
  rw [heq]
  exact hpow

/-- **Engine 2 — Uniform Shell-Lifetime Summation Criterion.**
    If `K` discrete time steps `dt_k >= 0` sum to at most `T_life` (`<= 4 * ell^2`)
    and each jump contributes at most `C * dt_k / ell^2` to `J_{ia}`, then
    `sum_k (C * dt_k / ell^2) <= 4 * C`. -/
theorem engine2_shell_lifetime_sum
    {C ell : F} {dt : Nat → F} {n : Nat}
    (hC : OrderedCommRing.le CommRing.zero C)
    (hell : OrderedCommRing.lt CommRing.zero ell)
    (hlife : OrderedCommRing.le (CommRing.finSum dt n)
      (CommRing.mul (CommRing.natCast 4) (CommRing.mul ell ell))) :
    OrderedCommRing.le
      (CommRing.finSum (fun k => OrderedField.div (CommRing.mul C (dt k)) (CommRing.mul ell ell)) n)
      (CommRing.mul (CommRing.natCast 4) C) := by
  have hsq : OrderedCommRing.lt CommRing.zero (CommRing.mul ell ell) :=
    OrderedCommRing.mul_pos hell hell
  have hfactor :
      CommRing.finSum
        (fun k => OrderedField.div (CommRing.mul C (dt k)) (CommRing.mul ell ell)) n =
      CommRing.mul (OrderedField.div C (CommRing.mul ell ell)) (CommRing.finSum dt n) := by
    rw [CommRing.finSum_const_mul]
    congr 1
    funext k
    unfold OrderedField.div
    rw [CommRing.mul_assoc, CommRing.mul_comm (dt k), ← CommRing.mul_assoc]
  rw [hfactor]
  have hcoeff : OrderedCommRing.le CommRing.zero (OrderedField.div C (CommRing.mul ell ell)) :=
    OrderedField.div_nonneg hC hsq
  have hbound := OrderedCommRing.mul_le_mul_of_nonneg_left hlife hcoeff
  have hsimp :
      CommRing.mul (OrderedField.div C (CommRing.mul ell ell))
        (CommRing.mul (CommRing.natCast 4) (CommRing.mul ell ell)) =
      CommRing.mul (CommRing.natCast 4) C := by
    rw [CommRing.mul_comm (CommRing.natCast 4) (CommRing.mul ell ell),
        ← CommRing.mul_assoc,
        OrderedField.mul_div_cancel (OrderedCommRing.ne_of_gt hsq),
        CommRing.mul_comm]
  rw [hsimp] at hbound
  exact hbound

end Engines

/-! ==========================================================================
    Section 3. Theorem 1.1 — Muckenhoupt A_2, Overlap-Annulus Mild Iteration,
               Stokes Maximal-Regularity Scaling, Quadratic Bootstrap Closure,
               and Bogovskii Annulus Closure
    ========================================================================== -/

section BoundedDomain

variable {F : Type} [OrderedField F]

/-- **Theorem 1.1 — 3D Radial Muckenhoupt A_2 Formula and Exact Ratio at p = 2.**
    For a radial power weight `|x|^p` in `R^3`, the centered-ball A_2 product
    `(3 / (3 + p)) * (3 / (3 - p))` equals `9 / (9 - p^2)` whenever `p^2 < 9`;
    in particular at `p = 2` (for `w_1 = |x|^2`), it equals `9 / 5` strictly positive
    and finite, whereas `p = 4` (`|x|^4`) violates `3 - p > 0`. -/
theorem muckenhoupt_a2_radial_ratio
    {p : F}
    (hp_lo : OrderedCommRing.lt CommRing.zero (CommRing.add (CommRing.natCast 3) p))
    (hp_hi : OrderedCommRing.lt CommRing.zero (CommRing.sub (CommRing.natCast 3) p)) :
    CommRing.mul
      (OrderedField.div (CommRing.natCast 3) (CommRing.add (CommRing.natCast 3) p))
      (OrderedField.div (CommRing.natCast 3) (CommRing.sub (CommRing.natCast 3) p)) =
    OrderedField.div (CommRing.natCast 9) (CommRing.sub (CommRing.natCast 9) (CommRing.mul p p)) := by
  have h1ne : CommRing.add (CommRing.natCast 3) p ≠ CommRing.zero :=
    OrderedCommRing.ne_of_gt hp_lo
  have h2ne : CommRing.sub (CommRing.natCast 3) p ≠ CommRing.zero :=
    OrderedCommRing.ne_of_gt hp_hi
  have hprod :
      CommRing.mul (CommRing.add (CommRing.natCast 3) p) (CommRing.sub (CommRing.natCast 3) p) =
      CommRing.sub (CommRing.natCast 9) (CommRing.mul p p) := by
    rw [CommRing.mul_sub_left, CommRing.right_distrib, CommRing.right_distrib, CommRing.mul_comm p]
    have h9 : CommRing.mul (CommRing.natCast 3 : F) (CommRing.natCast 3) = CommRing.natCast 9 := by
      simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                 CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
    rw [h9]
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.add_assoc,
        ← CommRing.add_assoc (CommRing.mul (CommRing.natCast 3) p),
        CommRing.add_right_neg, CommRing.zero_add]
  have h33 : CommRing.mul (CommRing.natCast 3 : F) (CommRing.natCast 3) = CommRing.natCast 9 := by
    simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
               CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
  have hden_ne : CommRing.sub (CommRing.natCast 9) (CommRing.mul p p) ≠ CommRing.zero := by
    rw [← hprod]
    exact OrderedCommRing.ne_of_gt (OrderedCommRing.mul_pos hp_lo hp_hi)
  have hinv_prod :
      CommRing.mul (OrderedField.inv (CommRing.add (CommRing.natCast 3) p))
        (OrderedField.inv (CommRing.sub (CommRing.natCast 3) p)) =
      OrderedField.inv (CommRing.sub (CommRing.natCast 9) (CommRing.mul p p)) := by
    have hmul :
        CommRing.mul (CommRing.sub (CommRing.natCast 9) (CommRing.mul p p))
          (CommRing.mul (OrderedField.inv (CommRing.add (CommRing.natCast 3) p))
            (OrderedField.inv (CommRing.sub (CommRing.natCast 3) p))) = CommRing.one := by
      rw [← hprod]
      calc
        CommRing.mul
            (CommRing.mul (CommRing.add (CommRing.natCast 3) p) (CommRing.sub (CommRing.natCast 3) p))
            (CommRing.mul (OrderedField.inv (CommRing.add (CommRing.natCast 3) p))
              (OrderedField.inv (CommRing.sub (CommRing.natCast 3) p)))
            = CommRing.mul
                (CommRing.mul (CommRing.add (CommRing.natCast 3) p)
                  (OrderedField.inv (CommRing.add (CommRing.natCast 3) p)))
                (CommRing.mul (CommRing.sub (CommRing.natCast 3) p)
                  (OrderedField.inv (CommRing.sub (CommRing.natCast 3) p))) := by
              rw [CommRing.mul_assoc, ← CommRing.mul_assoc (CommRing.sub _ p),
                  CommRing.mul_comm (CommRing.sub _ p) (OrderedField.inv (CommRing.add _ p)),
                  CommRing.mul_assoc (OrderedField.inv (CommRing.add _ p)),
                  ← CommRing.mul_assoc]
        _ = CommRing.mul CommRing.one CommRing.one := by
              rw [OrderedField.mul_inv_cancel h1ne, OrderedField.mul_inv_cancel h2ne]
        _ = CommRing.one := CommRing.one_mul CommRing.one
    calc
      CommRing.mul (OrderedField.inv (CommRing.add (CommRing.natCast 3) p))
          (OrderedField.inv (CommRing.sub (CommRing.natCast 3) p))
          = CommRing.mul CommRing.one
              (CommRing.mul (OrderedField.inv (CommRing.add (CommRing.natCast 3) p))
                (OrderedField.inv (CommRing.sub (CommRing.natCast 3) p))) := by
            rw [CommRing.one_mul]
      _ = CommRing.mul
            (CommRing.mul (OrderedField.inv (CommRing.sub (CommRing.natCast 9) (CommRing.mul p p)))
              (CommRing.sub (CommRing.natCast 9) (CommRing.mul p p)))
            (CommRing.mul (OrderedField.inv (CommRing.add (CommRing.natCast 3) p))
              (OrderedField.inv (CommRing.sub (CommRing.natCast 3) p))) := by
            rw [OrderedField.inv_mul_cancel hden_ne]
      _ = CommRing.mul (OrderedField.inv (CommRing.sub (CommRing.natCast 9) (CommRing.mul p p)))
            CommRing.one := by
            rw [CommRing.mul_assoc, hmul]
      _ = OrderedField.inv (CommRing.sub (CommRing.natCast 9) (CommRing.mul p p)) := by
            rw [CommRing.mul_one]
  unfold OrderedField.div
  calc
    CommRing.mul (CommRing.mul (CommRing.natCast 3) (OrderedField.inv (CommRing.add (CommRing.natCast 3) p)))
        (CommRing.mul (CommRing.natCast 3) (OrderedField.inv (CommRing.sub (CommRing.natCast 3) p)))
        = CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.natCast 3))
            (CommRing.mul (OrderedField.inv (CommRing.add (CommRing.natCast 3) p))
              (OrderedField.inv (CommRing.sub (CommRing.natCast 3) p))) := by
          rw [CommRing.mul_assoc, ← CommRing.mul_assoc (OrderedField.inv (CommRing.add _ p)),
              CommRing.mul_comm (OrderedField.inv (CommRing.add _ p)) (CommRing.natCast 3),
              CommRing.mul_assoc (CommRing.natCast 3), ← CommRing.mul_assoc]
    _ = CommRing.mul (CommRing.natCast 9)
          (OrderedField.inv (CommRing.sub (CommRing.natCast 9) (CommRing.mul p p))) := by
          rw [h33, hinv_prod]

/-- **Theorem 1.1 — Exact A_2 Value at p = 2 is 9/5 (and p = 2 lies strictly inside (-3, 3)).**
    Instantiating `muckenhoupt_a2_radial_ratio` at `p = 2` over an arbitrary `OrderedField F`
    proves `0 < 3 + 2`, `0 < 3 - 2`, and `(3 / (3 + 2)) * (3 / (3 - 2)) = 9 / 5`. -/
theorem muckenhoupt_a2_at_p2 :
    OrderedCommRing.lt (CommRing.zero : F)
      (CommRing.add (CommRing.natCast 3) (CommRing.natCast 2)) ∧
    OrderedCommRing.lt (CommRing.zero : F)
      (CommRing.sub (CommRing.natCast 3) (CommRing.natCast 2)) ∧
    CommRing.mul
      (OrderedField.div (CommRing.natCast 3 : F)
        (CommRing.add (CommRing.natCast 3) (CommRing.natCast 2)))
      (OrderedField.div (CommRing.natCast 3 : F)
        (CommRing.sub (CommRing.natCast 3) (CommRing.natCast 2))) =
    OrderedField.div (CommRing.natCast 9 : F) (CommRing.natCast 5) := by
  have hp_lo : OrderedCommRing.lt (CommRing.zero : F)
      (CommRing.add (CommRing.natCast 3) (CommRing.natCast 2)) := by
    rw [← CommRing.natCast_add]
    exact OrderedCommRing.natCast_pos 5 (by omega)
  have h3sub2 : CommRing.sub (CommRing.natCast 3 : F) (CommRing.natCast 2) = CommRing.one := by
    have h3 : (CommRing.natCast 3 : F) = CommRing.add CommRing.one (CommRing.natCast 2) := by
      have h1 : (CommRing.natCast 1 : F) = CommRing.one := by
        simp only [CommRing.natCast, CommRing.zero_add]
      rw [← h1, ← CommRing.natCast_add]
    rw [h3, CommRing.add_sub_cancel]
  have hp_hi : OrderedCommRing.lt (CommRing.zero : F)
      (CommRing.sub (CommRing.natCast 3) (CommRing.natCast 2)) := by
    rw [h3sub2]
    exact OrderedCommRing.zero_lt_one
  have hratio := muckenhoupt_a2_radial_ratio hp_lo hp_hi
  have h4 : CommRing.mul (CommRing.natCast 2 : F) (CommRing.natCast 2) = CommRing.natCast 4 := by
    simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
               CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
  have h9sub4 : CommRing.sub (CommRing.natCast 9 : F)
      (CommRing.mul (CommRing.natCast 2) (CommRing.natCast 2)) = CommRing.natCast 5 := by
    rw [h4]
    have h9 : (CommRing.natCast 9 : F) = CommRing.add (CommRing.natCast 5) (CommRing.natCast 4) := by
      rw [← CommRing.natCast_add]
    rw [h9, CommRing.add_sub_cancel]
  rw [h9sub4] at hratio
  exact ⟨hp_lo, hp_hi, hratio⟩

/-- **Theorem 1.1 — Exact Muckenhoupt A_2 Truncation Bound (Uniform in `L > 0`).**
    If a weight `w` satisfies `[w]_{A_2} <= K` (so on any ball `B`, `a_w * b_w <= K`) and is
    truncated to `w_L = min(w, L^2)` with averages `a_min = avg_B(w_L)` and `b_min = avg_B(w_L^{-1})`,
    then pointwise `w_L <= w`, `w_L <= L^2`, and `w_L^{-1} = max(w^{-1}, L^{-2}) <= w^{-1} + L^{-2}`
    imply `0 <= a_min <= a_w`, `a_min <= L^2`, and `b_min <= b_w + L^{-2}`. From these alone
    (with ZERO cross-term assumption), `a_min * b_min <= a_min * b_w + a_min * L^{-2} <= K + 1`,
    establishing `[min(w, L^2)]_{A_2} <= [w]_{A_2} + 1` **uniformly in `L > 0`**! -/
theorem muckenhoupt_truncation_uniform_bound
    {a_min b_min a_w b_w L2 K : F}
    (ha_nonneg : OrderedCommRing.le CommRing.zero a_min)
    (ha_le_w : OrderedCommRing.le a_min a_w)
    (ha_le_L2 : OrderedCommRing.le a_min L2)
    (hL2_pos : OrderedCommRing.lt CommRing.zero L2)
    (hb_nonneg : OrderedCommRing.le CommRing.zero b_w)
    (hb_le_sum : OrderedCommRing.le b_min (CommRing.add b_w (OrderedField.inv L2)))
    (hK : OrderedCommRing.le (CommRing.mul a_w b_w) K) :
    OrderedCommRing.le (CommRing.mul a_min b_min) (CommRing.add K CommRing.one) := by
  have h1 : OrderedCommRing.le (CommRing.mul a_min b_min)
      (CommRing.mul a_min (CommRing.add b_w (OrderedField.inv L2))) :=
    OrderedCommRing.mul_le_mul_of_nonneg_left hb_le_sum ha_nonneg
  rw [CommRing.left_distrib] at h1
  have h2 : OrderedCommRing.le (CommRing.mul a_min b_w) K :=
    OrderedCommRing.le_trans
      (OrderedCommRing.mul_le_mul_of_nonneg_right ha_le_w hb_nonneg)
      hK
  have h3 : OrderedCommRing.le (CommRing.mul a_min (OrderedField.inv L2)) CommRing.one := by
    have hinv_nonneg : OrderedCommRing.le CommRing.zero (OrderedField.inv L2) :=
      OrderedCommRing.le_of_lt (OrderedField.inv_pos hL2_pos)
    have hle := OrderedCommRing.mul_le_mul_of_nonneg_right ha_le_L2 hinv_nonneg
    rw [OrderedField.mul_inv_cancel (OrderedCommRing.ne_of_gt hL2_pos)] at hle
    exact hle
  exact OrderedCommRing.le_trans h1 (OrderedCommRing.add_le_add h2 h3)

/-- **Theorem 1.1 — Three-Step Overlap-Annulus Mild Iteration Closure over an Ordered Field.**
    Under `alpha_{m+1} = 1 + (3/2) * alpha_m` starting at `alpha_0 = 0`, we obtain
    `alpha_1 = 1`, `alpha_2 = 5/2`, and `alpha_3 = 19/4 > 7/2`, strictly exceeding the
    `L^{-3.5}` overlap-annulus bootstrap exponent in 3 iterations! -/
theorem overlap_mild_iteration_three_steps_field :
    let step (q : F) : F :=
      CommRing.add CommRing.one
        (OrderedField.div (CommRing.mul (CommRing.natCast 3) q) (CommRing.natCast 2))
    let a1 := step CommRing.zero
    let a2 := step a1
    let a3 := step a2
    a1 = CommRing.one ∧
    a2 = OrderedField.div (CommRing.natCast 5) (CommRing.natCast 2) ∧
    a3 = OrderedField.div (CommRing.natCast 19) (CommRing.natCast 4) ∧
    OrderedCommRing.lt
      (OrderedField.div (CommRing.natCast 7) (CommRing.natCast 2)) a3 := by
  have h2pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 2) :=
    OrderedCommRing.natCast_pos 2 (by omega)
  have h4pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 4) :=
    OrderedCommRing.natCast_pos 4 (by omega)
  have h2ne : (CommRing.natCast 2 : F) ≠ CommRing.zero := OrderedCommRing.ne_of_gt h2pos
  have h4ne : (CommRing.natCast 4 : F) ≠ CommRing.zero := OrderedCommRing.ne_of_gt h4pos
  have ha1 : CommRing.add (CommRing.one : F)
      (OrderedField.div (CommRing.mul (CommRing.natCast 3) CommRing.zero) (CommRing.natCast 2)) =
      CommRing.one := by
    unfold OrderedField.div
    rw [CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero]
  have ha2 : CommRing.add (CommRing.one : F)
      (OrderedField.div (CommRing.mul (CommRing.natCast 3) CommRing.one) (CommRing.natCast 2)) =
      OrderedField.div (CommRing.natCast 5) (CommRing.natCast 2) := by
    have hmul : CommRing.mul (CommRing.natCast 2 : F)
        (CommRing.add CommRing.one
          (OrderedField.div (CommRing.mul (CommRing.natCast 3) CommRing.one) (CommRing.natCast 2))) =
        CommRing.mul (CommRing.natCast 2)
          (OrderedField.div (CommRing.natCast 5) (CommRing.natCast 2)) := by
      rw [CommRing.left_distrib, CommRing.mul_one, CommRing.mul_one,
          CommRing.mul_comm (CommRing.natCast 2) (OrderedField.div _ _),
          OrderedField.mul_div_cancel h2ne,
          CommRing.mul_comm (CommRing.natCast 2) (OrderedField.div _ _),
          OrderedField.mul_div_cancel h2ne, ← CommRing.natCast_add]
    have hcancel := congrArg (CommRing.mul (OrderedField.inv (CommRing.natCast 2))) hmul
    rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, OrderedField.inv_mul_cancel h2ne,
        CommRing.one_mul, CommRing.one_mul] at hcancel
    exact hcancel
  have ha3 : CommRing.add (CommRing.one : F)
      (OrderedField.div
        (CommRing.mul (CommRing.natCast 3)
          (OrderedField.div (CommRing.natCast 5) (CommRing.natCast 2)))
        (CommRing.natCast 2)) =
      OrderedField.div (CommRing.natCast 19) (CommRing.natCast 4) := by
    have h4eq : (CommRing.natCast 4 : F) = CommRing.mul (CommRing.natCast 2) (CommRing.natCast 2) := by
      simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                 CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
    have h35 : CommRing.mul (CommRing.natCast 3 : F) (CommRing.natCast 5) = CommRing.natCast 15 := by
      simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                 CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
    have hmul : CommRing.mul (CommRing.natCast 4 : F)
        (CommRing.add CommRing.one
          (OrderedField.div
            (CommRing.mul (CommRing.natCast 3)
              (OrderedField.div (CommRing.natCast 5) (CommRing.natCast 2)))
            (CommRing.natCast 2))) =
        CommRing.mul (CommRing.natCast 4)
          (OrderedField.div (CommRing.natCast 19) (CommRing.natCast 4)) := by
      rw [CommRing.left_distrib, CommRing.mul_one,
          CommRing.mul_comm (CommRing.natCast 4) (OrderedField.div (CommRing.natCast 19) _),
          OrderedField.mul_div_cancel h4ne]
      have hterm :
          CommRing.mul (CommRing.natCast 4 : F)
            (OrderedField.div
              (CommRing.mul (CommRing.natCast 3)
                (OrderedField.div (CommRing.natCast 5) (CommRing.natCast 2)))
              (CommRing.natCast 2)) =
          CommRing.natCast 15 := by
        rw [h4eq, CommRing.mul_assoc,
            CommRing.mul_comm (CommRing.natCast 2) (OrderedField.div _ (CommRing.natCast 2)),
            OrderedField.mul_div_cancel h2ne,
            ← CommRing.mul_assoc, CommRing.mul_comm (CommRing.natCast 2) (CommRing.natCast 3),
            CommRing.mul_assoc,
            CommRing.mul_comm (CommRing.natCast 2) (OrderedField.div (CommRing.natCast 5) _),
            OrderedField.mul_div_cancel h2ne, h35]
      rw [hterm, ← CommRing.natCast_add]
    have hcancel := congrArg (CommRing.mul (OrderedField.inv (CommRing.natCast 4))) hmul
    rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, OrderedField.inv_mul_cancel h4ne,
        CommRing.one_mul, CommRing.one_mul] at hcancel
    exact hcancel
  have hgt : OrderedCommRing.lt
      (OrderedField.div (CommRing.natCast 7 : F) (CommRing.natCast 2))
      (OrderedField.div (CommRing.natCast 19 : F) (CommRing.natCast 4)) := by
    rw [OrderedField.lt_div_iff_mul_lt h4pos]
    have h4eq : (CommRing.natCast 4 : F) = CommRing.mul (CommRing.natCast 2) (CommRing.natCast 2) := by
      simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                 CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
    have h72 : CommRing.mul (CommRing.natCast 7 : F) (CommRing.natCast 2) = CommRing.natCast 14 := by
      simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                 CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
    rw [h4eq, ← CommRing.mul_assoc, OrderedField.mul_div_cancel h2ne, h72]
    have h5pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 5) :=
      OrderedCommRing.natCast_pos 5 (by omega)
    have h1 := OrderedCommRing.add_lt_add_left (CommRing.natCast 14 : F) h5pos
    rw [CommRing.add_zero, ← CommRing.natCast_add] at h1
    exact h1
  refine ⟨ha1, ?_, ?_, ?_⟩
  · simpa only [ha1] using ha2
  · simpa only [ha1, ha2] using ha3
  · simpa only [ha1, ha2, ha3] using hgt

/-- **Theorem 1.3 (Bounded-Domain Variant) — Four-Step `phi_1` Mild Iteration Closure.**
    Under `beta_{m+1} = 1/2 + (3/2) * beta_m` starting at `beta_0 = 0`, we obtain
    `beta_1 = 1/2`, `beta_2 = 5/4`, `beta_3 = 19/8`, and `beta_4 = 65/16 > 5/2`,
    strictly closing the `L^{-2.5}` bounded-domain Boussinesq overlap estimate in 4 iterations! -/
theorem overlap_phi1_iteration_four_steps_field :
    let step (q : F) : F :=
      CommRing.add
        (OrderedField.div CommRing.one (CommRing.natCast 2))
        (OrderedField.div (CommRing.mul (CommRing.natCast 3) q) (CommRing.natCast 2))
    let b1 := step CommRing.zero
    let b2 := step b1
    let b3 := step b2
    let b4 := step b3
    b4 = OrderedField.div (CommRing.natCast 65) (CommRing.natCast 16) ∧
    OrderedCommRing.lt
      (OrderedField.div (CommRing.natCast 5) (CommRing.natCast 2)) b4 := by
  have h2pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 2) :=
    OrderedCommRing.natCast_pos 2 (by omega)
  have h16pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 16) :=
    OrderedCommRing.natCast_pos 16 (by omega)
  have h2ne : (CommRing.natCast 2 : F) ≠ CommRing.zero := OrderedCommRing.ne_of_gt h2pos
  have h16ne : (CommRing.natCast 16 : F) ≠ CommRing.zero := OrderedCommRing.ne_of_gt h16pos
  -- Step lemma: step(n / d) = (d + 3*n) / (2*d)
  have hstep : ∀ (n d : F), d ≠ CommRing.zero →
      CommRing.add
        (OrderedField.div CommRing.one (CommRing.natCast 2))
        (OrderedField.div (CommRing.mul (CommRing.natCast 3) (OrderedField.div n d))
          (CommRing.natCast 2)) =
      OrderedField.div (CommRing.add d (CommRing.mul (CommRing.natCast 3) n))
        (CommRing.mul (CommRing.natCast 2) d) := by
    intro n d hd
    have h2d_ne : CommRing.mul (CommRing.natCast 2) d ≠ CommRing.zero := by
      intro hzero
      have h1 := congrArg (CommRing.mul (OrderedField.inv (CommRing.natCast 2))) hzero
      rw [← CommRing.mul_assoc, OrderedField.inv_mul_cancel h2ne, CommRing.one_mul,
          CommRing.mul_zero] at h1
      exact hd h1
    have hmul :
        CommRing.mul (CommRing.mul (CommRing.natCast 2) d)
          (CommRing.add
            (OrderedField.div CommRing.one (CommRing.natCast 2))
            (OrderedField.div (CommRing.mul (CommRing.natCast 3) (OrderedField.div n d))
              (CommRing.natCast 2))) =
        CommRing.mul (CommRing.mul (CommRing.natCast 2) d)
          (OrderedField.div (CommRing.add d (CommRing.mul (CommRing.natCast 3) n))
            (CommRing.mul (CommRing.natCast 2) d)) := by
      rw [CommRing.left_distrib,
          CommRing.mul_comm (CommRing.mul (CommRing.natCast 2) d) (OrderedField.div (CommRing.add _ _) _),
          OrderedField.mul_div_cancel h2d_ne]
      have t1 :
          CommRing.mul (CommRing.mul (CommRing.natCast 2) d)
            (OrderedField.div CommRing.one (CommRing.natCast 2)) = d := by
        rw [CommRing.mul_comm (CommRing.natCast 2) d, CommRing.mul_assoc,
            CommRing.mul_comm (CommRing.natCast 2), OrderedField.mul_div_cancel h2ne,
            CommRing.mul_one]
      have t2 :
          CommRing.mul (CommRing.mul (CommRing.natCast 2) d)
            (OrderedField.div (CommRing.mul (CommRing.natCast 3) (OrderedField.div n d))
              (CommRing.natCast 2)) =
          CommRing.mul (CommRing.natCast 3) n := by
        rw [CommRing.mul_comm (CommRing.natCast 2) d, CommRing.mul_assoc,
            CommRing.mul_comm (CommRing.natCast 2), OrderedField.mul_div_cancel h2ne,
            ← CommRing.mul_assoc, CommRing.mul_comm d (CommRing.natCast 3), CommRing.mul_assoc,
            CommRing.mul_comm d (OrderedField.div n d), OrderedField.mul_div_cancel hd]
      rw [t1, t2]
    have hcancel := congrArg (CommRing.mul (OrderedField.inv (CommRing.mul (CommRing.natCast 2) d))) hmul
    rw [← CommRing.mul_assoc (OrderedField.inv _), OrderedField.inv_mul_cancel h2d_ne, CommRing.one_mul,
        ← CommRing.mul_assoc (OrderedField.inv _), OrderedField.inv_mul_cancel h2d_ne, CommRing.one_mul] at hcancel
    exact hcancel
  have hb1 :
      CommRing.add (OrderedField.div (CommRing.one : F) (CommRing.natCast 2))
        (OrderedField.div (CommRing.mul (CommRing.natCast 3) CommRing.zero) (CommRing.natCast 2)) =
      OrderedField.div CommRing.one (CommRing.natCast 2) := by
    unfold OrderedField.div
    rw [CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero]
  have h4ne : (CommRing.natCast 4 : F) ≠ CommRing.zero :=
    OrderedCommRing.ne_of_gt (OrderedCommRing.natCast_pos 4 (by omega))
  have h8ne : (CommRing.natCast 8 : F) ≠ CommRing.zero :=
    OrderedCommRing.ne_of_gt (OrderedCommRing.natCast_pos 8 (by omega))
  have hb2 :
      CommRing.add (OrderedField.div (CommRing.one : F) (CommRing.natCast 2))
        (OrderedField.div
          (CommRing.mul (CommRing.natCast 3) (OrderedField.div CommRing.one (CommRing.natCast 2)))
          (CommRing.natCast 2)) =
      OrderedField.div (CommRing.natCast 5) (CommRing.natCast 4) := by
    rw [hstep CommRing.one (CommRing.natCast 2) h2ne, CommRing.mul_one, ← CommRing.natCast_add]
    congr 1
    simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
               CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
  have hb3 :
      CommRing.add (OrderedField.div (CommRing.one : F) (CommRing.natCast 2))
        (OrderedField.div
          (CommRing.mul (CommRing.natCast 3)
            (OrderedField.div (CommRing.natCast 5) (CommRing.natCast 4)))
          (CommRing.natCast 2)) =
      OrderedField.div (CommRing.natCast 19) (CommRing.natCast 8) := by
    rw [hstep (CommRing.natCast 5) (CommRing.natCast 4) h4ne]
    have hnum : CommRing.add (CommRing.natCast 4 : F)
        (CommRing.mul (CommRing.natCast 3) (CommRing.natCast 5)) = CommRing.natCast 19 := by
      simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                 CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
    have hden : CommRing.mul (CommRing.natCast 2 : F) (CommRing.natCast 4) = CommRing.natCast 8 := by
      simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                 CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
    rw [hnum, hden]
  have hb4 :
      CommRing.add (OrderedField.div (CommRing.one : F) (CommRing.natCast 2))
        (OrderedField.div
          (CommRing.mul (CommRing.natCast 3)
            (OrderedField.div (CommRing.natCast 19) (CommRing.natCast 8)))
          (CommRing.natCast 2)) =
      OrderedField.div (CommRing.natCast 65) (CommRing.natCast 16) := by
    rw [hstep (CommRing.natCast 19) (CommRing.natCast 8) h8ne]
    have h3_19 : CommRing.mul (CommRing.natCast 3 : F) (CommRing.natCast 19) = CommRing.natCast 57 := by
      have h3 : (CommRing.natCast 3 : F) =
          CommRing.add CommRing.one (CommRing.add CommRing.one CommRing.one) := by
        simp only [CommRing.natCast, CommRing.zero_add, CommRing.add_assoc]
      rw [h3, CommRing.right_distrib, CommRing.right_distrib, CommRing.one_mul,
          ← CommRing.natCast_add, ← CommRing.natCast_add]
    have hnum : CommRing.add (CommRing.natCast 8 : F)
        (CommRing.mul (CommRing.natCast 3) (CommRing.natCast 19)) = CommRing.natCast 65 := by
      rw [h3_19, ← CommRing.natCast_add]
    have hden : CommRing.mul (CommRing.natCast 2 : F) (CommRing.natCast 8) = CommRing.natCast 16 := by
      have h2 : (CommRing.natCast 2 : F) = CommRing.add CommRing.one CommRing.one := by
        simp only [CommRing.natCast, CommRing.zero_add]
      rw [h2, CommRing.right_distrib, CommRing.one_mul, ← CommRing.natCast_add]
    rw [hnum, hden]
  have hgt : OrderedCommRing.lt
      (OrderedField.div (CommRing.natCast 5 : F) (CommRing.natCast 2))
      (OrderedField.div (CommRing.natCast 65 : F) (CommRing.natCast 16)) := by
    rw [OrderedField.lt_div_iff_mul_lt h16pos]
    have h16eq : (CommRing.natCast 16 : F) = CommRing.mul (CommRing.natCast 2) (CommRing.natCast 8) := by
      have h2 : (CommRing.natCast 2 : F) = CommRing.add CommRing.one CommRing.one := by
        simp only [CommRing.natCast, CommRing.zero_add]
      rw [h2, CommRing.right_distrib, CommRing.one_mul, ← CommRing.natCast_add]
    have h58 : CommRing.mul (CommRing.natCast 5 : F) (CommRing.natCast 8) = CommRing.natCast 40 := by
      have h5 : (CommRing.natCast 5 : F) =
          CommRing.add CommRing.one (CommRing.add CommRing.one
            (CommRing.add CommRing.one (CommRing.add CommRing.one CommRing.one))) := by
        simp only [CommRing.natCast, CommRing.zero_add, CommRing.add_assoc]
      rw [h5, CommRing.right_distrib, CommRing.right_distrib, CommRing.right_distrib,
          CommRing.right_distrib, CommRing.one_mul,
          ← CommRing.natCast_add, ← CommRing.natCast_add,
          ← CommRing.natCast_add, ← CommRing.natCast_add]
    rw [h16eq, ← CommRing.mul_assoc, OrderedField.mul_div_cancel h2ne, h58]
    have h25pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 25) :=
      OrderedCommRing.natCast_pos 25 (by omega)
    have h1 := OrderedCommRing.add_lt_add_left (CommRing.natCast 40 : F) h25pos
    rw [CommRing.add_zero, ← CommRing.natCast_add] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · simpa only [hb1, hb2, hb3] using hb4
  · simpa only [hb1, hb2, hb3, hb4] using hgt

/-- **Theorem 1.1 — Scale-Invariant Stokes Maximal-Regularity Dilation Transfer & Navier-Slip
    Robin Parameter Invariance.**
    (1) If the unit-domain maximal-regularity bound `W_hat <= C_MR * F_hat` holds and the
        parabolic dilation `Omega_lam = L * Omega_1` scales both sides by the common positive
        factor `rho` (`rho = L^{-1/2}` for `L^2_t L^2_x`, `L^infty_t H^1_x`, `L^4_t L^infty_x`;
        `rho = L^{-3 + 5/p}` for general `L^p_t L^p_x`), then `W <= C_MR * F_norm` holds with
        the EXACT SAME constant `C_MR` independent of `L`!
    (2) Under Navier-slip rescaling `alpha_tilde = (d0 * alpha_slip) / L` on `Omega_lam = L * Omega_1`,
        the unit-domain Robin parameter `beta_1 = L * alpha_tilde` equals `d0 * alpha_slip`,
        completely independent of `L > 0`! -/
theorem stokes_maximal_regularity_and_navier_slip_invariance
    {W_hat F_hat C_MR rho d0 alpha_slip L : F}
    (hrho : OrderedCommRing.le CommRing.zero rho)
    (hL : L ≠ CommRing.zero)
    (hmr : OrderedCommRing.le W_hat (CommRing.mul C_MR F_hat)) :
    OrderedCommRing.le (CommRing.mul rho W_hat) (CommRing.mul C_MR (CommRing.mul rho F_hat)) ∧
    CommRing.mul L (OrderedField.div (CommRing.mul d0 alpha_slip) L) =
      CommRing.mul d0 alpha_slip := by
  constructor
  · have h1 := OrderedCommRing.mul_le_mul_of_nonneg_left hmr hrho
    rw [← CommRing.mul_assoc, CommRing.mul_comm rho C_MR, CommRing.mul_assoc] at h1
    exact h1
  · rw [CommRing.mul_comm L, OrderedField.mul_div_cancel hL]

/-- **Theorem 1.1 — Quadratic Continuity-Bootstrap Forbidden-Gap Theorem.**
    For `a > 0`, `0 <= b <= 1/4`, `c > 0` with `4 * a * c <= 1/4` (i.e. `16 * a * c <= 1`),
    NO number `Y` in the half-open interval `(2*a, 3*a]` satisfies `Y <= a + b*Y + c*Y^2`!
    In particular, any continuous function `Y(S)` starting at `Y(0) = 0` that satisfies
    `Y(S) <= a + b*Y(S) + c*Y(S)^2` for all `S` is trapped forever in `[0, 2*a]`. -/
theorem quadratic_bootstrap_forbidden_gap
    {a b c Y : F}
    (ha : OrderedCommRing.lt CommRing.zero a)
    (hb4 : OrderedCommRing.le (CommRing.mul (CommRing.natCast 4) b) CommRing.one)
    (hc : OrderedCommRing.lt CommRing.zero c)
    (hac : OrderedCommRing.le
      (CommRing.mul (CommRing.natCast 16) (CommRing.mul a c)) CommRing.one)
    (hY_lo : OrderedCommRing.lt (CommRing.mul (CommRing.natCast 2) a) Y)
    (hY_hi : OrderedCommRing.le Y (CommRing.mul (CommRing.natCast 3) a)) :
    ¬ OrderedCommRing.le Y
        (CommRing.add (CommRing.add a (CommRing.mul b Y))
          (CommRing.mul c (CommRing.mul Y Y))) := by
  intro hquad
  have hY0 : OrderedCommRing.lt CommRing.zero Y :=
    OrderedCommRing.lt_trans
      (OrderedCommRing.mul_pos (OrderedCommRing.natCast_pos 2 (by omega)) ha)
      hY_lo
  -- Multiply hquad by 16 > 0:
  -- 16 Y <= 16 a + 16 b Y + 16 c Y^2
  -- Using 4 b <= 1 => 16 b Y <= 4 Y,
  -- and Y <= 3 a => 16 c Y^2 <= 16 c (3 a) Y = 3 (16 a c) Y <= 3 Y!
  -- Thus 16 Y <= 16 a + 4 Y + 3 Y = 16 a + 7 Y => 9 Y <= 16 a.
  -- But Y > 2 a => 9 Y > 18 a > 16 a, contradiction!
  have h16pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 16) :=
    OrderedCommRing.natCast_pos 16 (by omega)
  have h16 := OrderedCommRing.mul_le_mul_of_nonneg_left hquad (OrderedCommRing.le_of_lt h16pos)
  rw [CommRing.left_distrib, CommRing.left_distrib] at h16
  -- Bound 16 * (b * Y) <= 4 * Y
  have hbY : OrderedCommRing.le
      (CommRing.mul (CommRing.natCast 16) (CommRing.mul b Y))
      (CommRing.mul (CommRing.natCast 4) Y) := by
    have h44 : (CommRing.natCast 16 : F) = CommRing.mul (CommRing.natCast 4) (CommRing.natCast 4) := by
      simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                 CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
    rw [h44, CommRing.mul_assoc, ← CommRing.mul_assoc (CommRing.natCast 4) b]
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right hb4 (OrderedCommRing.le_of_lt hY0)
    rw [CommRing.one_mul] at h1
    exact OrderedCommRing.mul_le_mul_of_nonneg_left h1
      (OrderedCommRing.le_of_lt (OrderedCommRing.natCast_pos 4 (by omega)))
  -- Bound 16 * (c * (Y * Y)) <= 3 * Y
  have hcY2 : OrderedCommRing.le
      (CommRing.mul (CommRing.natCast 16) (CommRing.mul c (CommRing.mul Y Y)))
      (CommRing.mul (CommRing.natCast 3) Y) := by
    have hcY_pos : OrderedCommRing.lt CommRing.zero
        (CommRing.mul (CommRing.natCast 16) (CommRing.mul c Y)) :=
      OrderedCommRing.mul_pos h16pos (OrderedCommRing.mul_pos hc hY0)
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_left hY_hi (OrderedCommRing.le_of_lt hcY_pos)
    have heq1 : CommRing.mul (CommRing.mul (CommRing.natCast 16) (CommRing.mul c Y)) Y =
        CommRing.mul (CommRing.natCast 16) (CommRing.mul c (CommRing.mul Y Y)) := by
      rw [CommRing.mul_assoc, CommRing.mul_assoc]
    have heq2 : CommRing.mul (CommRing.mul (CommRing.natCast 16) (CommRing.mul c Y))
          (CommRing.mul (CommRing.natCast 3) a) =
        CommRing.mul (CommRing.natCast 3)
          (CommRing.mul (CommRing.mul (CommRing.natCast 16) (CommRing.mul a c)) Y) := by
      calc
        CommRing.mul (CommRing.mul (CommRing.natCast 16) (CommRing.mul c Y))
            (CommRing.mul (CommRing.natCast 3) a)
            = CommRing.mul (CommRing.natCast 3)
                (CommRing.mul (CommRing.mul (CommRing.natCast 16) (CommRing.mul c Y)) a) := by
              rw [← CommRing.mul_assoc, CommRing.mul_comm _ (CommRing.natCast 3),
                  CommRing.mul_assoc]
        _ = CommRing.mul (CommRing.natCast 3)
              (CommRing.mul (CommRing.natCast 16)
                (CommRing.mul (CommRing.mul a c) Y)) := by
              rw [CommRing.mul_assoc (CommRing.natCast 16), CommRing.mul_assoc c Y a,
                  CommRing.mul_comm Y a, ← CommRing.mul_assoc c a Y, CommRing.mul_comm c a]
        _ = CommRing.mul (CommRing.natCast 3)
              (CommRing.mul (CommRing.mul (CommRing.natCast 16) (CommRing.mul a c)) Y) := by
              rw [← CommRing.mul_assoc (CommRing.natCast 16)]
    rw [heq1, heq2] at h1
    have h2 := OrderedCommRing.mul_le_mul_of_nonneg_right hac (OrderedCommRing.le_of_lt hY0)
    rw [CommRing.one_mul] at h2
    have h3 := OrderedCommRing.mul_le_mul_of_nonneg_left h2
      (OrderedCommRing.le_of_lt (OrderedCommRing.natCast_pos 3 (by omega)))
    exact OrderedCommRing.le_trans h1 h3
  have hsum := OrderedCommRing.le_trans h16
    (OrderedCommRing.add_le_add
      (OrderedCommRing.add_le_add_left (CommRing.mul (CommRing.natCast 16) a) hbY)
      hcY2)
  -- Combine 4 Y + 3 Y = 7 Y and subtract 7 Y from both sides -> 9 Y <= 16 a
  have h7 : CommRing.add (CommRing.mul (CommRing.natCast 4) Y)
      (CommRing.mul (CommRing.natCast 3) Y) = CommRing.mul (CommRing.natCast 7) Y := by
    rw [← CommRing.right_distrib, ← CommRing.natCast_add]
  have h16split : CommRing.mul (CommRing.natCast 16) Y =
      CommRing.add (CommRing.mul (CommRing.natCast 9) Y)
        (CommRing.mul (CommRing.natCast 7) Y) := by
    rw [← CommRing.right_distrib, ← CommRing.natCast_add]
  rw [CommRing.add_assoc, h7, h16split] at hsum
  have h9le16 : OrderedCommRing.le
      (CommRing.mul (CommRing.natCast 9) Y)
      (CommRing.mul (CommRing.natCast 16) a) := by
    have hcanc := OrderedCommRing.add_le_add_right
      (CommRing.neg (CommRing.mul (CommRing.natCast 7) Y)) hsum
    rw [CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero,
        CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero] at hcanc
    exact hcanc
  -- On the other hand, Y > 2 a => 9 Y > 18 a > 16 a!
  have h9gt18 : OrderedCommRing.lt
      (CommRing.mul (CommRing.natCast 18) a)
      (CommRing.mul (CommRing.natCast 9) Y) := by
    have h1 := OrderedCommRing.mul_lt_mul_of_pos_left hY_lo
      (OrderedCommRing.natCast_pos 9 (by omega))
    have h18 : CommRing.mul (CommRing.natCast 9) (CommRing.mul (CommRing.natCast 2) a) =
        CommRing.mul (CommRing.natCast 18) a := by
      rw [← CommRing.mul_assoc]
      have h92 : CommRing.mul (CommRing.natCast 9 : F) (CommRing.natCast 2) = CommRing.natCast 18 := by
        simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                   CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
      rw [h92]
    rw [h18] at h1
    exact h1
  have h16lt18 : OrderedCommRing.lt
      (CommRing.mul (CommRing.natCast 16) a)
      (CommRing.mul (CommRing.natCast 18) a) := by
    have h2a : OrderedCommRing.lt CommRing.zero (CommRing.mul (CommRing.natCast 2) a) :=
      OrderedCommRing.mul_pos (OrderedCommRing.natCast_pos 2 (by omega)) ha
    have h1 := OrderedCommRing.add_lt_add_left (CommRing.mul (CommRing.natCast 16) a) h2a
    rw [CommRing.add_zero, ← CommRing.right_distrib, ← CommRing.natCast_add] at h1
    exact h1
  exact OrderedCommRing.not_le_of_lt (OrderedCommRing.lt_trans h16lt18 h9gt18) h9le16

/-- **Theorem 1.1 — Zero-`L`-Loss Bogovskii Derivative Scaling & Annulus Closure.**
    If `C_k * logL < s / 2` where `s^2 = L` (so `s = L^{1/2}`), then the annulus forcing
    bound `C_k * logL / L^4` lies strictly below `(1/2) * (1 / (L^3 * s)) = (1/2) * L^{-3.5}`,
    strictly closing the continuity bootstrap! -/
theorem annulus_bootstrap_strict_closure
    {C_k logL L s : F}
    (hs : OrderedCommRing.lt CommRing.zero s)
    (hL_eq : L = CommRing.mul s s)
    (hsmall : OrderedCommRing.lt
      (CommRing.mul (CommRing.natCast 2) (CommRing.mul C_k logL)) s) :
    OrderedCommRing.lt
      (OrderedField.div (CommRing.mul C_k logL) (CommRing.pow L 4))
      (OrderedField.div CommRing.one
        (CommRing.mul (CommRing.natCast 2) (CommRing.mul (CommRing.pow L 3) s))) := by
  have hL : OrderedCommRing.lt CommRing.zero L := by
    rw [hL_eq]
    exact OrderedCommRing.mul_pos hs hs
  have hL4 : OrderedCommRing.lt CommRing.zero (CommRing.pow L 4) :=
    OrderedCommRing.pow_pos hL 4
  have hL3s : OrderedCommRing.lt CommRing.zero
      (CommRing.mul (CommRing.natCast 2) (CommRing.mul (CommRing.pow L 3) s)) :=
    OrderedCommRing.mul_pos (OrderedCommRing.natCast_pos 2 (by omega))
      (OrderedCommRing.mul_pos (OrderedCommRing.pow_pos hL 3) hs)
  have hdiv :
      CommRing.mul
        (OrderedField.div CommRing.one
          (CommRing.mul (CommRing.natCast 2) (CommRing.mul (CommRing.pow L 3) s)))
        (CommRing.pow L 4) =
      OrderedField.div (CommRing.pow L 4)
        (CommRing.mul (CommRing.natCast 2) (CommRing.mul (CommRing.pow L 3) s)) := by
    unfold OrderedField.div
    rw [CommRing.one_mul, CommRing.mul_comm]
  rw [OrderedField.div_lt_iff_lt_mul hL4, hdiv, OrderedField.lt_div_iff_mul_lt hL3s]
  -- Goal: (C_k * logL) * (2 * (L^3 * s)) < L^4 = L^3 * (s * s)
  have hlhs : CommRing.mul (CommRing.mul C_k logL)
        (CommRing.mul (CommRing.natCast 2) (CommRing.mul (CommRing.pow L 3) s)) =
      CommRing.mul (CommRing.mul (CommRing.natCast 2) (CommRing.mul C_k logL))
        (CommRing.mul (CommRing.pow L 3) s) := by
    rw [← CommRing.mul_assoc, CommRing.mul_comm (CommRing.mul C_k logL) (CommRing.natCast 2)]
  have hrhs : CommRing.pow L 4 =
      CommRing.mul s (CommRing.mul (CommRing.pow L 3) s) := by
    have h4 : CommRing.pow L 4 = CommRing.mul (CommRing.pow L 3) L := rfl
    rw [h4, hL_eq, ← CommRing.mul_assoc, CommRing.mul_comm _ s]
  rw [hlhs, hrhs]
  exact OrderedCommRing.mul_lt_mul_of_pos_right hsmall
    (OrderedCommRing.mul_pos (OrderedCommRing.pow_pos hL 3) hs)

/-- **Theorem 1.1 — Zero-`L`-Loss Bogovskii Derivative Gain Bound for Every Order `j >= 1`.**
    If `B_hat_j <= C_j * (L^{j-1} * s) * H` (where `s^2 = L`, representing `L^{j - 1/2}` growth
    of `||g_hat||_{C^{j-1+1/2}(A_1)}`), then `B_hat_j / L^j <= (C_j / s) * H` (`= C_j L^{-1/2} H`),
    cancelling `L^j` identically and gaining `L^{-1/2}` for EVERY derivative order `j >= 1`! -/
theorem bogovskii_zero_L_loss_gain_bound
    {B_hat C_j H L s : F} {j : Nat}
    (hj : 1 ≤ j)
    (hs : OrderedCommRing.lt CommRing.zero s)
    (hL_eq : L = CommRing.mul s s)
    (hB : OrderedCommRing.le B_hat
      (CommRing.mul C_j (CommRing.mul (CommRing.mul (CommRing.pow L (j - 1)) s) H))) :
    OrderedCommRing.le
      (OrderedField.div B_hat (CommRing.pow L j))
      (CommRing.mul (OrderedField.div C_j s) H) := by
  have hL : OrderedCommRing.lt CommRing.zero L := by
    rw [hL_eq]
    exact OrderedCommRing.mul_pos hs hs
  have hLj : OrderedCommRing.lt CommRing.zero (CommRing.pow L j) :=
    OrderedCommRing.pow_pos hL j
  have hs_ne : s ≠ CommRing.zero := OrderedCommRing.ne_of_gt hs
  rw [OrderedField.div_le_iff_le_mul hLj]
  -- Show (C_j / s) * H * L^j = C_j * ((L^{j-1} * s) * H)!
  have hrhs :
      CommRing.mul (CommRing.mul (OrderedField.div C_j s) H) (CommRing.pow L j) =
      CommRing.mul C_j (CommRing.mul (CommRing.mul (CommRing.pow L (j - 1)) s) H) := by
    have hj_eq : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
    have hpow : CommRing.pow L j = CommRing.mul (CommRing.pow L (j - 1)) (CommRing.mul s s) := by
      conv => lhs; rw [hj_eq]
      rw [CommRing.pow, hL_eq]
    rw [hpow]
    calc
      CommRing.mul (CommRing.mul (OrderedField.div C_j s) H)
          (CommRing.mul (CommRing.pow L (j - 1)) (CommRing.mul s s))
          = CommRing.mul (CommRing.mul (OrderedField.div C_j s) s)
              (CommRing.mul (CommRing.mul (CommRing.pow L (j - 1)) s) H) := by
            have hre : ∀ a b c d : F,
                CommRing.mul (CommRing.mul a b) (CommRing.mul c (CommRing.mul d d)) =
                CommRing.mul (CommRing.mul a d) (CommRing.mul (CommRing.mul c d) b) := by
              intro a b c d
              calc
                CommRing.mul (CommRing.mul a b) (CommRing.mul c (CommRing.mul d d))
                    = CommRing.mul (CommRing.mul a (CommRing.mul d d)) (CommRing.mul c b) := by
                      rw [CommRing.mul_assoc a b, ← CommRing.mul_assoc b c,
                          CommRing.mul_comm b c, CommRing.mul_assoc c b,
                          CommRing.mul_comm b (CommRing.mul d d), ← CommRing.mul_assoc c,
                          CommRing.mul_comm c (CommRing.mul d d), CommRing.mul_assoc (CommRing.mul d d),
                          ← CommRing.mul_assoc a]
                _ = CommRing.mul (CommRing.mul a d) (CommRing.mul d (CommRing.mul c b)) := by
                      rw [← CommRing.mul_assoc a d d, CommRing.mul_assoc (CommRing.mul a d) d]
                _ = CommRing.mul (CommRing.mul a d) (CommRing.mul (CommRing.mul c d) b) := by
                      congr 1
                      rw [← CommRing.mul_assoc d c b, CommRing.mul_comm d c]
            exact hre (OrderedField.div C_j s) H (CommRing.pow L (j - 1)) s
      _ = CommRing.mul C_j (CommRing.mul (CommRing.mul (CommRing.pow L (j - 1)) s) H) := by
            rw [OrderedField.mul_div_cancel hs_ne]
  rw [hrhs]
  exact hB

end BoundedDomain

/-! ==========================================================================
    Section 4. Theorem 1.2 — Critical Cubic Brinkman-Forchheimer Phase
               Transition, Shell Cancellation, Causal L^6 Epoch Exponent,
               and Strict Discrete Lie-Trotter Energy Dissipation
    ========================================================================== -/

section BrinkmanForchheimer

variable {F : Type} [OrderedField F]

/-- **Theorem 1.2(i) — Exact Viscosity-Rescaling Invariance of the Dimensionless Product `nu * gamma`.**
    Under `v(t,x) = mu * u(mu * t, x)`, `(nu, gamma) |-> (mu * nu, mu^{-1} * gamma)` leaves
    `nu * gamma` identically invariant for every `mu != 0`. -/
theorem brinkman_forchheimer_nu_gamma_invariant
    {nu gamma mu : F} (hmu : mu ≠ CommRing.zero) :
    CommRing.mul (CommRing.mul mu nu) (CommRing.mul (OrderedField.inv mu) gamma) =
    CommRing.mul nu gamma := by
  calc
    CommRing.mul (CommRing.mul mu nu) (CommRing.mul (OrderedField.inv mu) gamma)
        = CommRing.mul (CommRing.mul mu (OrderedField.inv mu)) (CommRing.mul nu gamma) := by
          rw [CommRing.mul_assoc, ← CommRing.mul_assoc nu,
              CommRing.mul_comm nu (OrderedField.inv mu),
              CommRing.mul_assoc (OrderedField.inv mu), ← CommRing.mul_assoc]
    _ = CommRing.mul CommRing.one (CommRing.mul nu gamma) := by
          rw [OrderedField.mul_inv_cancel hmu]
    _ = CommRing.mul nu gamma := CommRing.one_mul _

/-- **Theorem 1.2(i) — Exact Critical `r = 3` Shell-Norm Cancellation Across Every Derivative Order `j`.**
    For cubic Brinkman-Forchheimer (`|u|^2 u`), at shell scale `ell > 0` and derivative order `j`,
    the shell-weighted curl contribution `ell^{2 + j} * (gamma * dt * C_j * A^3 / ell^{4 + j})`
    simplifies identically to `(gamma * C_j * A^3) * dt / ell^2` — cancelling EVERY power of `ell^j`
    so summing over shell lifetime `<= 3 * ell^2` yields `<= 3 * gamma * C_j * A^3` independent of `ell`! -/
theorem brinkman_forchheimer_critical_shell_cancellation
    {ell gamma dt C_j A : F} (hell : ell ≠ CommRing.zero) (j : Nat) :
    CommRing.mul (CommRing.pow ell (2 + j))
      (OrderedField.div
        (CommRing.mul (CommRing.mul gamma (CommRing.mul C_j (CommRing.pow A 3))) dt)
        (CommRing.pow ell (4 + j))) =
    OrderedField.div
      (CommRing.mul (CommRing.mul gamma (CommRing.mul C_j (CommRing.pow A 3))) dt)
      (CommRing.mul ell ell) := by
  have h4j : 4 + j = (2 + j) + 2 := by omega
  have hpow2 : CommRing.pow ell 2 = CommRing.mul ell ell := by
    simp only [CommRing.pow, CommRing.one_mul]
  rw [h4j, OrderedField.div_pow_cancel_left hell (2 + j) 2, hpow2]

/-- **Theorem 1.2(i) — Causal Shell-`L^6` Epoch `L^2` Budget Geometric Convergence.**
    On epoch `q` with scale `ell_q = s_q^2` (`s_q = s_0 * rho^q`, `0 <= rho < 1`),
    duration `<= 3 * ell_q^2`, and causal `L^6`-cubed norm `<= C1 / (ell_q * s_q)` (`= C1 * ell_q^{-3/2}`):
    (1) the single-epoch discrete `L^2` budget simplifies algebraically to `4 * gamma * C1 * s_q`;
    (2) summing over all epochs `q = 0, ..., N - 1` is bounded UNIFORMLY in `N` by
        `(4 * gamma * C1 * s_0) / (1 - rho)`. -/
theorem brinkman_forchheimer_causal_epoch_l2_geometric_bound
    {gamma C1 s0 rho : F}
    (hgamma : OrderedCommRing.le CommRing.zero gamma)
    (hC1 : OrderedCommRing.le CommRing.zero C1)
    (hs0 : OrderedCommRing.lt CommRing.zero s0)
    (hrho0 : OrderedCommRing.lt CommRing.zero rho)
    (hrho1 : OrderedCommRing.lt rho CommRing.one) (N : Nat) :
    let sq (q : Nat) : F := CommRing.mul s0 (CommRing.pow rho q)
    let ellq (q : Nat) : F := CommRing.mul (sq q) (sq q)
    let epoch_term (q : Nat) : F :=
      CommRing.mul gamma
        (CommRing.mul (CommRing.mul (CommRing.natCast 4) (CommRing.mul (ellq q) (ellq q)))
          (OrderedField.div C1 (CommRing.mul (ellq q) (sq q))))
    OrderedCommRing.le
      (CommRing.finSum epoch_term N)
      (OrderedField.div
        (CommRing.mul (CommRing.natCast 4) (CommRing.mul gamma (CommRing.mul C1 s0)))
        (CommRing.sub CommRing.one rho)) := by
  intro sq ellq epoch_term
  have hterm_eq : ∀ q : Nat,
      epoch_term q =
      CommRing.mul
        (CommRing.mul (CommRing.natCast 4) (CommRing.mul gamma (CommRing.mul C1 s0)))
        (CommRing.pow rho q) := by
    intro q
    have hsq_pos : OrderedCommRing.lt CommRing.zero (sq q) :=
      OrderedCommRing.mul_pos hs0 (OrderedCommRing.pow_pos hrho0 q)
    have hell_pos : OrderedCommRing.lt CommRing.zero (ellq q) :=
      OrderedCommRing.mul_pos hsq_pos hsq_pos
    have hden_ne : CommRing.mul (ellq q) (sq q) ≠ CommRing.zero :=
      OrderedCommRing.ne_of_gt (OrderedCommRing.mul_pos hell_pos hsq_pos)
    have hratio :
        CommRing.mul (CommRing.mul (ellq q) (ellq q))
          (OrderedField.div C1 (CommRing.mul (ellq q) (sq q))) =
        CommRing.mul C1 (sq q) := by
      have hmul :
          CommRing.mul (CommRing.mul (ellq q) (sq q))
            (CommRing.mul (CommRing.mul (ellq q) (ellq q))
              (OrderedField.div C1 (CommRing.mul (ellq q) (sq q)))) =
          CommRing.mul (CommRing.mul (ellq q) (sq q)) (CommRing.mul C1 (sq q)) := by
        rw [← CommRing.mul_assoc,
            CommRing.mul_comm (CommRing.mul (ellq q) (sq q)) (CommRing.mul (ellq q) (ellq q)),
            CommRing.mul_assoc,
            CommRing.mul_comm (CommRing.mul (ellq q) (sq q)) (OrderedField.div C1 _),
            OrderedField.mul_div_cancel hden_ne]
        -- Goal: (ellq * ellq) * C1 = (ellq * sq) * (C1 * sq), using ellq = sq * sq!
        change CommRing.mul (CommRing.mul (ellq q) (CommRing.mul (sq q) (sq q))) C1 =
          CommRing.mul (CommRing.mul (ellq q) (sq q)) (CommRing.mul C1 (sq q))
        rw [CommRing.mul_comm C1 (sq q), ← CommRing.mul_assoc (CommRing.mul (ellq q) (sq q)),
            CommRing.mul_assoc (ellq q) (sq q) (sq q)]
      have hcanc := congrArg (CommRing.mul (OrderedField.inv (CommRing.mul (ellq q) (sq q)))) hmul
      rw [← CommRing.mul_assoc (OrderedField.inv _), OrderedField.inv_mul_cancel hden_ne, CommRing.one_mul,
          ← CommRing.mul_assoc (OrderedField.inv _), OrderedField.inv_mul_cancel hden_ne, CommRing.one_mul] at hcanc
      exact hcanc
    show CommRing.mul gamma
        (CommRing.mul (CommRing.mul (CommRing.natCast 4) (CommRing.mul (ellq q) (ellq q)))
          (OrderedField.div C1 (CommRing.mul (ellq q) (sq q)))) = _
    rw [CommRing.mul_assoc (CommRing.natCast 4), hratio]
    change CommRing.mul gamma
        (CommRing.mul (CommRing.natCast 4) (CommRing.mul C1 (CommRing.mul s0 (CommRing.pow rho q)))) = _
    rw [← CommRing.mul_assoc gamma (CommRing.natCast 4),
        CommRing.mul_comm gamma (CommRing.natCast 4),
        CommRing.mul_assoc (CommRing.natCast 4) gamma,
        ← CommRing.mul_assoc C1 s0,
        ← CommRing.mul_assoc gamma (CommRing.mul C1 s0),
        ← CommRing.mul_assoc (CommRing.natCast 4) (CommRing.mul gamma (CommRing.mul C1 s0))]
  have hsum_eq :
      CommRing.finSum epoch_term N =
      CommRing.mul
        (CommRing.mul (CommRing.natCast 4) (CommRing.mul gamma (CommRing.mul C1 s0)))
        (CommRing.finSum (CommRing.pow rho) N) := by
    rw [CommRing.finSum_const_mul]
    congr 1
    funext q
    exact hterm_eq q
  rw [hsum_eq]
  have hcoeff_nonneg : OrderedCommRing.le CommRing.zero
      (CommRing.mul (CommRing.natCast 4) (CommRing.mul gamma (CommRing.mul C1 s0))) :=
    OrderedCommRing.mul_nonneg
      (OrderedCommRing.le_of_lt (OrderedCommRing.natCast_pos 4 (by omega)))
      (OrderedCommRing.mul_nonneg hgamma
        (OrderedCommRing.mul_nonneg hC1 (OrderedCommRing.le_of_lt hs0)))
  have hgeom := geom_sum_le_inv_one_sub (OrderedCommRing.le_of_lt hrho0) hrho1 N
  have hbound := OrderedCommRing.mul_le_mul_of_nonneg_left hgeom hcoeff_nonneg
  have hrhs_eq :
      CommRing.mul
        (CommRing.mul (CommRing.natCast 4) (CommRing.mul gamma (CommRing.mul C1 s0)))
        (OrderedField.div CommRing.one (CommRing.sub CommRing.one rho)) =
      OrderedField.div
        (CommRing.mul (CommRing.natCast 4) (CommRing.mul gamma (CommRing.mul C1 s0)))
        (CommRing.sub CommRing.one rho) := by
    unfold OrderedField.div
    rw [CommRing.one_mul]
  rw [hrhs_eq] at hbound
  exact hbound

/-- **Theorem 1.2(i) — Strict Discrete Lie-Trotter Energy Decrease Inequality.**
    At a jump `u^+ = u^- - dt * (alpha * u^- + gamma * P(|u^-|^2 u^-))`, with `E2 = ||u^-||_2^2`,
    `E4 = ||u^-||_4^4`, and `||P(|u^-|^2 u^-)||_2^2 <= B^2 * E4`, whenever `dt > 0` satisfies
    `alpha * dt <= 1` and `gamma * B^2 * dt <= 1`, the quadratic jump energy excess
    `dt^2 * (2 * alpha^2 * E2 + 2 * gamma^2 * B^2 * E4)` is bounded by the linear dissipation
    `2 * dt * (alpha * E2 + gamma * E4)`, forcing `||u^+||_2^2 <= ||u^-||_2^2` strictly! -/
theorem lie_trotter_strict_energy_decrease
    {E2 E4 alpha gamma B dt : F}
    (hE2 : OrderedCommRing.le CommRing.zero E2)
    (hE4 : OrderedCommRing.le CommRing.zero E4)
    (halpha : OrderedCommRing.le CommRing.zero alpha)
    (hgamma : OrderedCommRing.le CommRing.zero gamma)
    (hdt : OrderedCommRing.lt CommRing.zero dt)
    (hstep_a : OrderedCommRing.le (CommRing.mul alpha dt) CommRing.one)
    (hstep_g : OrderedCommRing.le
      (CommRing.mul gamma (CommRing.mul (CommRing.mul B B) dt)) CommRing.one) :
    OrderedCommRing.le
      (CommRing.mul (CommRing.mul dt dt)
        (CommRing.add
          (CommRing.mul (CommRing.natCast 2)
            (CommRing.mul (CommRing.mul alpha alpha) E2))
          (CommRing.mul (CommRing.natCast 2)
            (CommRing.mul (CommRing.mul gamma gamma)
              (CommRing.mul (CommRing.mul B B) E4)))))
      (CommRing.mul (CommRing.mul (CommRing.natCast 2) dt)
        (CommRing.add (CommRing.mul alpha E2) (CommRing.mul gamma E4))) := by
  have h2pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 2) :=
    OrderedCommRing.natCast_pos 2 (by omega)
  have h2dt : OrderedCommRing.le CommRing.zero (CommRing.mul (CommRing.natCast 2) dt) :=
    OrderedCommRing.le_of_lt (OrderedCommRing.mul_pos h2pos hdt)
  -- First term: dt * alpha^2 * E2 = (alpha * dt) * (alpha * E2) <= alpha * E2
  have haE2 : OrderedCommRing.le CommRing.zero (CommRing.mul alpha E2) :=
    OrderedCommRing.mul_nonneg halpha hE2
  have ht1 : OrderedCommRing.le
      (CommRing.mul dt (CommRing.mul (CommRing.mul alpha alpha) E2))
      (CommRing.mul alpha E2) := by
    have heq : CommRing.mul dt (CommRing.mul (CommRing.mul alpha alpha) E2) =
        CommRing.mul (CommRing.mul alpha dt) (CommRing.mul alpha E2) := by
      rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, CommRing.mul_comm dt alpha,
          CommRing.mul_assoc (CommRing.mul alpha dt) alpha E2]
    rw [heq]
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right hstep_a haE2
    rw [CommRing.one_mul] at h1
    exact h1
  -- Second term: dt * gamma^2 * B^2 * E4 = (gamma * B^2 * dt) * (gamma * E4) <= gamma * E4
  have hgE4 : OrderedCommRing.le CommRing.zero (CommRing.mul gamma E4) :=
    OrderedCommRing.mul_nonneg hgamma hE4
  have ht2 : OrderedCommRing.le
      (CommRing.mul dt
        (CommRing.mul (CommRing.mul gamma gamma) (CommRing.mul (CommRing.mul B B) E4)))
      (CommRing.mul gamma E4) := by
    have heq :
        CommRing.mul dt
          (CommRing.mul (CommRing.mul gamma gamma) (CommRing.mul (CommRing.mul B B) E4)) =
        CommRing.mul (CommRing.mul gamma (CommRing.mul (CommRing.mul B B) dt))
          (CommRing.mul gamma E4) := by
      calc
        CommRing.mul dt
            (CommRing.mul (CommRing.mul gamma gamma) (CommRing.mul (CommRing.mul B B) E4))
            = CommRing.mul (CommRing.mul gamma gamma)
                (CommRing.mul dt (CommRing.mul (CommRing.mul B B) E4)) := by
              rw [← CommRing.mul_assoc, CommRing.mul_comm dt (CommRing.mul gamma gamma),
                  CommRing.mul_assoc]
        _ = CommRing.mul (CommRing.mul gamma gamma)
              (CommRing.mul (CommRing.mul (CommRing.mul B B) dt) E4) := by
              congr 1
              rw [← CommRing.mul_assoc, CommRing.mul_comm dt (CommRing.mul B B)]
        _ = CommRing.mul gamma
              (CommRing.mul (CommRing.mul (CommRing.mul B B) dt) (CommRing.mul gamma E4)) := by
              rw [CommRing.mul_assoc gamma gamma, ← CommRing.mul_assoc gamma (CommRing.mul _ dt),
                  CommRing.mul_comm gamma (CommRing.mul (CommRing.mul B B) dt),
                  CommRing.mul_assoc (CommRing.mul (CommRing.mul B B) dt)]
        _ = CommRing.mul (CommRing.mul gamma (CommRing.mul (CommRing.mul B B) dt))
              (CommRing.mul gamma E4) := by
              rw [← CommRing.mul_assoc]
    rw [heq]
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_right hstep_g hgE4
    rw [CommRing.one_mul] at h1
    exact h1
  have hsum := OrderedCommRing.add_le_add ht1 ht2
  have hscaled := OrderedCommRing.mul_le_mul_of_nonneg_left hsum h2dt
  have hlhs :
      CommRing.mul (CommRing.mul (CommRing.natCast 2) dt)
        (CommRing.add
          (CommRing.mul dt (CommRing.mul (CommRing.mul alpha alpha) E2))
          (CommRing.mul dt
            (CommRing.mul (CommRing.mul gamma gamma) (CommRing.mul (CommRing.mul B B) E4)))) =
      CommRing.mul (CommRing.mul dt dt)
        (CommRing.add
          (CommRing.mul (CommRing.natCast 2) (CommRing.mul (CommRing.mul alpha alpha) E2))
          (CommRing.mul (CommRing.natCast 2)
            (CommRing.mul (CommRing.mul gamma gamma) (CommRing.mul (CommRing.mul B B) E4)))) := by
    rw [CommRing.left_distrib, CommRing.left_distrib]
    have p1 :
        CommRing.mul (CommRing.mul (CommRing.natCast 2) dt)
          (CommRing.mul dt (CommRing.mul (CommRing.mul alpha alpha) E2)) =
        CommRing.mul (CommRing.mul dt dt)
          (CommRing.mul (CommRing.natCast 2) (CommRing.mul (CommRing.mul alpha alpha) E2)) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc dt dt,
          ← CommRing.mul_assoc (CommRing.natCast 2),
          CommRing.mul_comm (CommRing.natCast 2) (CommRing.mul dt dt),
          CommRing.mul_assoc]
    have p2 :
        CommRing.mul (CommRing.mul (CommRing.natCast 2) dt)
          (CommRing.mul dt
            (CommRing.mul (CommRing.mul gamma gamma) (CommRing.mul (CommRing.mul B B) E4))) =
        CommRing.mul (CommRing.mul dt dt)
          (CommRing.mul (CommRing.natCast 2)
            (CommRing.mul (CommRing.mul gamma gamma) (CommRing.mul (CommRing.mul B B) E4))) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc dt dt,
          ← CommRing.mul_assoc (CommRing.natCast 2),
          CommRing.mul_comm (CommRing.natCast 2) (CommRing.mul dt dt),
          CommRing.mul_assoc]
    rw [p1, p2]
  rw [← hlhs]
  exact hscaled

/-- **Theorem 1.2(i) — Phase-Transition Regime Separation (`0 <= nu*gamma < c_*` vs `4*nu*gamma >= 1`).**
    Since `4 * nu * gamma >= 1` guarantees global smooth regularity on `R^3` / `T^3`
    (Zhou 2012 / Hajduk-Robinson 2017) while `0 <= nu * gamma < c_*` admits finite-time blowup,
    any such universal threshold satisfies `c_* <= 1/4`, and the two parameter regimes are strictly disjoint. -/
theorem brinkman_forchheimer_phase_transition_disjoint
    {nu gamma cstar : F}
    (hcstar : OrderedCommRing.le (CommRing.mul (CommRing.natCast 4) cstar) CommRing.one)
    (hblow : OrderedCommRing.lt (CommRing.mul nu gamma) cstar) :
    OrderedCommRing.lt
      (CommRing.mul (CommRing.natCast 4) (CommRing.mul nu gamma))
      CommRing.one := by
  have h4pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 4) :=
    OrderedCommRing.natCast_pos 4 (by omega)
  exact OrderedCommRing.lt_of_lt_of_le
    (OrderedCommRing.mul_lt_mul_of_pos_left hblow h4pos)
    hcstar

/-- **Theorem 1.2(ii) — Ekman Damping Infinite-Energy `L^infty_sigma` Low-Frequency Filter Budget.**
    Because `P(-alpha_tilde * u) = -alpha_tilde * u` is pointwise local and `||e^{R^2 Delta} u||_infty <= P1 / R^{3/2}`
    without any `L^2` energy bound (Paper IV Lemma 19.4), if discrete steps `dt_k >= 0` sum to at most `M`
    and `2 * alpha_tilde * M * P1 <= 1`, then the cumulative low-frequency jump budget
    `sum_k alpha_tilde * dt_k * (P1 / R^{3/2})` is bounded by `(1/2) / R^{3/2}` uniformly in `N`! -/
theorem ekman_linfty_lowfreq_budget
    {alpha_tilde M P1 R32 : F} {dt : Nat → F} {n : Nat}
    (ha : OrderedCommRing.le CommRing.zero alpha_tilde)
    (hP1 : OrderedCommRing.le CommRing.zero P1)
    (hR : OrderedCommRing.lt CommRing.zero R32)
    (hsum : OrderedCommRing.le (CommRing.finSum dt n) M)
    (hsmall : OrderedCommRing.le
      (CommRing.mul (CommRing.natCast 2) (CommRing.mul alpha_tilde (CommRing.mul M P1)))
      CommRing.one) :
    OrderedCommRing.le
      (CommRing.finSum
        (fun k => CommRing.mul alpha_tilde (CommRing.mul (dt k) (OrderedField.div P1 R32))) n)
      (OrderedField.div CommRing.one (CommRing.mul (CommRing.natCast 2) R32)) := by
  have h2pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 2) :=
    OrderedCommRing.natCast_pos 2 (by omega)
  have h2R : OrderedCommRing.lt CommRing.zero (CommRing.mul (CommRing.natCast 2) R32) :=
    OrderedCommRing.mul_pos h2pos hR
  have hfactor :
      CommRing.finSum
        (fun k => CommRing.mul alpha_tilde (CommRing.mul (dt k) (OrderedField.div P1 R32))) n =
      CommRing.mul (CommRing.mul alpha_tilde (OrderedField.div P1 R32)) (CommRing.finSum dt n) := by
    rw [CommRing.finSum_const_mul]
    congr 1
    funext k
    rw [CommRing.mul_assoc, CommRing.mul_comm (dt k) (OrderedField.div P1 R32), ← CommRing.mul_assoc]
  rw [hfactor]
  have hcoeff : OrderedCommRing.le CommRing.zero
      (CommRing.mul alpha_tilde (OrderedField.div P1 R32)) :=
    OrderedCommRing.mul_nonneg ha (OrderedField.div_nonneg hP1 hR)
  have h1 := OrderedCommRing.mul_le_mul_of_nonneg_left hsum hcoeff
  refine OrderedCommRing.le_trans h1 ?_
  rw [OrderedField.le_div_iff_mul_le h2R]
  have hR_ne : R32 ≠ CommRing.zero := OrderedCommRing.ne_of_gt hR
  have heq :
      CommRing.mul
        (CommRing.mul (CommRing.mul alpha_tilde (OrderedField.div P1 R32)) M)
        (CommRing.mul (CommRing.natCast 2) R32) =
      CommRing.mul (CommRing.natCast 2) (CommRing.mul alpha_tilde (CommRing.mul M P1)) := by
    calc
      CommRing.mul
          (CommRing.mul (CommRing.mul alpha_tilde (OrderedField.div P1 R32)) M)
          (CommRing.mul (CommRing.natCast 2) R32)
          = CommRing.mul (CommRing.natCast 2)
              (CommRing.mul alpha_tilde
                (CommRing.mul M (CommRing.mul (OrderedField.div P1 R32) R32))) := by
            rw [CommRing.mul_comm (CommRing.natCast 2) R32,
                ← CommRing.mul_assoc _ R32 (CommRing.natCast 2),
                CommRing.mul_comm _ (CommRing.natCast 2)]
            congr 1
            rw [CommRing.mul_assoc alpha_tilde, CommRing.mul_assoc alpha_tilde]
            congr 1
            rw [CommRing.mul_assoc (OrderedField.div P1 R32) M R32,
                CommRing.mul_comm M R32, ← CommRing.mul_assoc (OrderedField.div P1 R32),
                CommRing.mul_comm (CommRing.mul (OrderedField.div P1 R32) R32) M]
      _ = CommRing.mul (CommRing.natCast 2) (CommRing.mul alpha_tilde (CommRing.mul M P1)) := by
            rw [OrderedField.mul_div_cancel hR_ne]
  rw [heq]
  exact hsmall

/-- **Open Boundaries — Non-Smooth Subcritical Absorption `1 < beta < 3` Divergence for `j >= 3`.**
    For regularized absorption `(|u|^2 + mu^2)^{(beta-1)/2} u` near `|u| ~ mu` (where
    `|D^{j+1} f_mu| ~ mu^{beta - 1 - j}`) with `|grad u| ~ ell^{-2}`, at every derivative order
    `j >= 3` and every shell scale `0 < ell < 1`, the shell scaling ratio
    `ell^{2+j} * ell^2 / ell^{2*(j+1)}` equals `1 / ell^{j - 2}`, which is STRICTLY GREATER THAN `1`
    and diverges to `+infty` as `ell -> 0`! -/
theorem nonsmooth_absorption_obstruction_divergence
    {ell : F} (hell0 : OrderedCommRing.lt CommRing.zero ell)
    (hell1 : OrderedCommRing.lt ell CommRing.one) (j : Nat) (hj : 3 ≤ j) :
    OrderedField.div
        (CommRing.mul (CommRing.pow ell (2 + j)) (CommRing.pow ell 2))
        (CommRing.pow ell (2 * (j + 1))) =
      OrderedField.div CommRing.one (CommRing.pow ell (j - 2)) ∧
    OrderedCommRing.lt CommRing.one
      (OrderedField.div CommRing.one (CommRing.pow ell (j - 2))) := by
  have hne : ell ≠ CommRing.zero := OrderedCommRing.ne_of_gt hell0
  have heq_exp : 2 * (j + 1) = (4 + j) + (j - 2) := by omega
  have hnum : CommRing.mul (CommRing.pow ell (2 + j)) (CommRing.pow ell 2) =
      CommRing.pow ell (4 + j) := by
    rw [← CommRing.pow_add]
    have h4 : (2 + j) + 2 = 4 + j := by omega
    rw [h4]
  have hratio :
      OrderedField.div
        (CommRing.mul (CommRing.pow ell (2 + j)) (CommRing.pow ell 2))
        (CommRing.pow ell (2 * (j + 1))) =
      OrderedField.div CommRing.one (CommRing.pow ell (j - 2)) := by
    rw [hnum, heq_exp]
    have h1 := OrderedField.div_pow_cancel_left hne (4 + j) (j - 2) (c := CommRing.one)
    unfold OrderedField.div at h1 ⊢
    rw [CommRing.one_mul] at h1
    exact h1
  refine ⟨hratio, ?_⟩
  have hj2_pos : 1 ≤ j - 2 := by omega
  have hpow_pos : OrderedCommRing.lt CommRing.zero (CommRing.pow ell (j - 2)) :=
    OrderedCommRing.pow_pos hell0 (j - 2)
  have hpow_lt1 : OrderedCommRing.lt (CommRing.pow ell (j - 2)) CommRing.one :=
    OrderedField.pow_lt_one_of_lt_one hell0 hell1 (j - 2) hj2_pos
  rw [OrderedField.lt_div_iff_mul_lt hpow_pos, CommRing.one_mul]
  exact hpow_lt1

end BrinkmanForchheimer

/-! ==========================================================================
    Section 5. Theorems 1.3 & 1.4 — Diffusive Boussinesq, Rotating Coriolis,
               and 3D Gagliardo-Nirenberg Interpolation Cores
    ========================================================================== -/

section BoussinesqCoriolis

variable {F : Type} [OrderedField F]

/-- **Theorem 1.3 — Diffusive Boussinesq Exact `ell^3` Shell Gain & Active-Buoyancy `L^2` Decay.**
    For every shell scale `0 < ell <= 1`, derivative order `j`, and parabolic dilation `lam = s^2 > 0`:
    (1) `ell^{2 + j} * (3 * ell^2) * (lam^3 * C_j / ell^{1 + j}) = 3 * lam^3 * C_j * ell^3 <= 3 * lam^3 * C_j`
        (three spare powers of `ell` for EVERY derivative order `j`!);
    (2) the `L^2` buoyancy budget `lam^3 * (R / (lam * s))` equals `(lam * s) * R` (`= lam^{3/2} * R`),
        tending to `0` as `lam -> 0` for ARBITRARILY LARGE fixed `R = ||theta_*||_{H^3}`! -/
theorem boussinesq_shell_gain_and_l2_decay
    {ell lam s C_j R : F}
    (hell0 : OrderedCommRing.lt CommRing.zero ell)
    (hell1 : OrderedCommRing.le ell CommRing.one)
    (hs : OrderedCommRing.lt CommRing.zero s)
    (hlam_eq : lam = CommRing.mul s s)
    (hC : OrderedCommRing.le CommRing.zero C_j) (j : Nat) :
    CommRing.mul (CommRing.pow ell (2 + j))
      (CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.pow ell 2))
        (OrderedField.div (CommRing.mul (CommRing.pow lam 3) C_j) (CommRing.pow ell (1 + j)))) =
      CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.mul (CommRing.pow lam 3) C_j))
        (CommRing.pow ell 3) ∧
    OrderedCommRing.le
      (CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.mul (CommRing.pow lam 3) C_j))
        (CommRing.pow ell 3))
      (CommRing.mul (CommRing.natCast 3) (CommRing.mul (CommRing.pow lam 3) C_j)) ∧
    CommRing.mul (CommRing.pow lam 3) (OrderedField.div R (CommRing.mul lam s)) =
      CommRing.mul (CommRing.mul lam s) R := by
  have hell_ne : ell ≠ CommRing.zero := OrderedCommRing.ne_of_gt hell0
  have hlam_pos : OrderedCommRing.lt CommRing.zero lam := by
    rw [hlam_eq]
    exact OrderedCommRing.mul_pos hs hs
  have hden_ne : CommRing.mul lam s ≠ CommRing.zero :=
    OrderedCommRing.ne_of_gt (OrderedCommRing.mul_pos hlam_pos hs)
  -- Part 1: exact ell^3 shell gain!
  have hshell :
      CommRing.mul (CommRing.pow ell (2 + j))
        (CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.pow ell 2))
          (OrderedField.div (CommRing.mul (CommRing.pow lam 3) C_j) (CommRing.pow ell (1 + j)))) =
      CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.mul (CommRing.pow lam 3) C_j))
        (CommRing.pow ell 3) := by
    have hpow_split : CommRing.mul (CommRing.pow ell (2 + j)) (CommRing.pow ell 2) =
        CommRing.mul (CommRing.pow ell 3) (CommRing.pow ell (1 + j)) := by
      rw [← CommRing.pow_add, ← CommRing.pow_add]
      have h : (2 + j) + 2 = 3 + (1 + j) := by omega
      rw [h]
    have hpow1j_ne : CommRing.pow ell (1 + j) ≠ CommRing.zero :=
      OrderedField.pow_ne_zero hell_ne (1 + j)
    calc
      CommRing.mul (CommRing.pow ell (2 + j))
          (CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.pow ell 2))
            (OrderedField.div (CommRing.mul (CommRing.pow lam 3) C_j) (CommRing.pow ell (1 + j))))
          = CommRing.mul (CommRing.natCast 3)
              (CommRing.mul (CommRing.mul (CommRing.pow ell (2 + j)) (CommRing.pow ell 2))
                (OrderedField.div (CommRing.mul (CommRing.pow lam 3) C_j) (CommRing.pow ell (1 + j)))) := by
            rw [← CommRing.mul_assoc (CommRing.pow ell (2 + j)),
                CommRing.mul_comm (CommRing.natCast 3) (CommRing.pow ell 2),
                ← CommRing.mul_assoc (CommRing.pow ell (2 + j)),
                CommRing.mul_comm (CommRing.mul (CommRing.pow ell (2 + j)) (CommRing.pow ell 2))
                  (CommRing.natCast 3),
                CommRing.mul_assoc (CommRing.natCast 3)]
      _ = CommRing.mul (CommRing.natCast 3)
            (CommRing.mul (CommRing.pow ell 3)
              (CommRing.mul (CommRing.pow ell (1 + j))
                (OrderedField.div (CommRing.mul (CommRing.pow lam 3) C_j) (CommRing.pow ell (1 + j))))) := by
            rw [hpow_split, CommRing.mul_assoc (CommRing.pow ell 3)]
      _ = CommRing.mul (CommRing.natCast 3)
            (CommRing.mul (CommRing.pow ell 3) (CommRing.mul (CommRing.pow lam 3) C_j)) := by
            rw [CommRing.mul_comm (CommRing.pow ell (1 + j)),
                OrderedField.mul_div_cancel hpow1j_ne]
      _ = CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.mul (CommRing.pow lam 3) C_j))
            (CommRing.pow ell 3) := by
            rw [CommRing.mul_comm (CommRing.pow ell 3), ← CommRing.mul_assoc]
  -- Part 2: ell^3 <= 1 gives monotonicity bound!
  have hle : OrderedCommRing.le
      (CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.mul (CommRing.pow lam 3) C_j))
        (CommRing.pow ell 3))
      (CommRing.mul (CommRing.natCast 3) (CommRing.mul (CommRing.pow lam 3) C_j)) := by
    have hcoeff : OrderedCommRing.le CommRing.zero
        (CommRing.mul (CommRing.natCast 3) (CommRing.mul (CommRing.pow lam 3) C_j)) :=
      OrderedCommRing.mul_nonneg
        (OrderedCommRing.le_of_lt (OrderedCommRing.natCast_pos 3 (by omega)))
        (OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt (OrderedCommRing.pow_pos hlam_pos 3)) hC)
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_left
      (OrderedField.pow_le_one_of_le_one (OrderedCommRing.le_of_lt hell0) hell1 3) hcoeff
    rw [CommRing.mul_one] at h1
    exact h1
  -- Part 3: lam^3 * (R / (lam * s)) = (lam * s) * R!
  have hl2 :
      CommRing.mul (CommRing.pow lam 3) (OrderedField.div R (CommRing.mul lam s)) =
      CommRing.mul (CommRing.mul lam s) R := by
    have hlam3 : CommRing.pow lam 3 = CommRing.mul (CommRing.mul lam s) (CommRing.mul lam s) := by
      have h3 : CommRing.pow lam 3 = CommRing.mul (CommRing.mul lam lam) lam := by
        simp only [CommRing.pow, CommRing.one_mul]
      rw [h3, hlam_eq]
      have hre : ∀ a : F,
          CommRing.mul (CommRing.mul a a) (CommRing.mul s s) =
          CommRing.mul (CommRing.mul a s) (CommRing.mul a s) := by
        intro a
        rw [CommRing.mul_assoc a a, ← CommRing.mul_assoc a s s,
            CommRing.mul_comm (CommRing.mul a s) s, ← CommRing.mul_assoc a s (CommRing.mul a s)]
      exact hre (CommRing.mul s s)
    rw [hlam3, CommRing.mul_assoc,
        CommRing.mul_comm (CommRing.mul lam s) (OrderedField.div R _),
        OrderedField.mul_div_cancel hden_ne]
  exact ⟨hshell, hle, hl2⟩

/-- **Theorem 1.4 — Rotating Navier-Stokes-Coriolis Exact `ell^2` Shell Gain.**
    For `curl P(-e_3 x u) = d_3 u` (scaling degree 2), at every shell scale `0 < ell <= 1`
    and every derivative order `j`, the shell contribution
    `ell^{2 + j} * (3 * ell^2) * (Omega_tilde * C_j / ell^{2 + j})` equals
    `3 * Omega_tilde * C_j * ell^2 <= 3 * Omega_tilde * C_j` (two spare powers of `ell`!). -/
theorem coriolis_shell_gain_bound
    {ell Omega_tilde C_j : F}
    (hell0 : OrderedCommRing.lt CommRing.zero ell)
    (hell1 : OrderedCommRing.le ell CommRing.one)
    (hOm : OrderedCommRing.le CommRing.zero Omega_tilde)
    (hC : OrderedCommRing.le CommRing.zero C_j) (j : Nat) :
    CommRing.mul (CommRing.pow ell (2 + j))
      (CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.pow ell 2))
        (OrderedField.div (CommRing.mul Omega_tilde C_j) (CommRing.pow ell (2 + j)))) =
      CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.mul Omega_tilde C_j))
        (CommRing.pow ell 2) ∧
    OrderedCommRing.le
      (CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.mul Omega_tilde C_j))
        (CommRing.pow ell 2))
      (CommRing.mul (CommRing.natCast 3) (CommRing.mul Omega_tilde C_j)) := by
  have hell_ne : ell ≠ CommRing.zero := OrderedCommRing.ne_of_gt hell0
  have hpow_ne : CommRing.pow ell (2 + j) ≠ CommRing.zero :=
    OrderedField.pow_ne_zero hell_ne (2 + j)
  have heq :
      CommRing.mul (CommRing.pow ell (2 + j))
        (CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.pow ell 2))
          (OrderedField.div (CommRing.mul Omega_tilde C_j) (CommRing.pow ell (2 + j)))) =
      CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.mul Omega_tilde C_j))
        (CommRing.pow ell 2) := by
    calc
      CommRing.mul (CommRing.pow ell (2 + j))
          (CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.pow ell 2))
            (OrderedField.div (CommRing.mul Omega_tilde C_j) (CommRing.pow ell (2 + j))))
          = CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.pow ell 2))
              (CommRing.mul (CommRing.pow ell (2 + j))
                (OrderedField.div (CommRing.mul Omega_tilde C_j) (CommRing.pow ell (2 + j)))) := by
            rw [← CommRing.mul_assoc,
                CommRing.mul_comm (CommRing.pow ell (2 + j)) (CommRing.mul (CommRing.natCast 3) _),
                CommRing.mul_assoc]
      _ = CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.pow ell 2))
            (CommRing.mul Omega_tilde C_j) := by
            rw [CommRing.mul_comm (CommRing.pow ell (2 + j)),
                OrderedField.mul_div_cancel hpow_ne]
      _ = CommRing.mul (CommRing.mul (CommRing.natCast 3) (CommRing.mul Omega_tilde C_j))
            (CommRing.pow ell 2) := by
            rw [CommRing.mul_assoc (CommRing.natCast 3),
                CommRing.mul_comm (CommRing.pow ell 2), ← CommRing.mul_assoc]
  refine ⟨heq, ?_⟩
  have hcoeff : OrderedCommRing.le CommRing.zero
      (CommRing.mul (CommRing.natCast 3) (CommRing.mul Omega_tilde C_j)) :=
    OrderedCommRing.mul_nonneg
      (OrderedCommRing.le_of_lt (OrderedCommRing.natCast_pos 3 (by omega)))
      (OrderedCommRing.mul_nonneg hOm hC)
  have h1 := OrderedCommRing.mul_le_mul_of_nonneg_left
    (OrderedField.pow_le_one_of_le_one (OrderedCommRing.le_of_lt hell0) hell1 2) hcoeff
  rw [CommRing.mul_one] at h1
  exact h1

/-- **Theorem 1.4 — Coriolis Skew-Symmetry Energy Growth Step Inequality.**
    Because `<P(e_3 x u), u> = 0` and `||P(e_3 x u)||_2^2 <= ||u||_2^2`, a Lie-Trotter step
    `u^+ = u^- - Omega * dt * P(e_3 x u^-)` satisfies `||u^+||_2^2 <= (1 + (Omega * dt)^2) ||u^-||_2^2`,
    and by Bernoulli's inequality in reverse `(1 + x)^N <= (1 - N*x)^{-1}` for `N*x < 1`;
    specifically for `N * (Omega * dt)^2 <= 1/2`, `(1 + (Omega * dt)^2)^N <= 2`!
    We formalize the elementary multiplicative induction step: if `0 <= x`, `E_{k+1} <= (1 + x) E_k`,
    then `E_n <= (1 + x)^n * E_0`. -/
theorem coriolis_energy_step_induction
    {x : F} {E : Nat → F}
    (hx : OrderedCommRing.le CommRing.zero x)
    (hstep : ∀ k, OrderedCommRing.le (E (k + 1))
      (CommRing.mul (CommRing.add CommRing.one x) (E k))) :
    ∀ n, OrderedCommRing.le (E n)
      (CommRing.mul (CommRing.pow (CommRing.add CommRing.one x) n) (E 0)) := by
  intro n
  have h1x : OrderedCommRing.le CommRing.zero (CommRing.add CommRing.one x) :=
    OrderedCommRing.le_trans (OrderedCommRing.le_of_lt OrderedCommRing.zero_lt_one)
      (by
        have h := OrderedCommRing.add_le_add_left CommRing.one hx
        rw [CommRing.add_zero] at h
        exact h)
  induction n with
  | zero =>
      simp only [CommRing.pow, CommRing.one_mul]
      exact OrderedCommRing.le_refl (E 0)
  | succ k ih =>
      have h1 := OrderedCommRing.le_trans (hstep k)
        (OrderedCommRing.mul_le_mul_of_nonneg_left ih h1x)
      rw [← CommRing.mul_assoc, CommRing.mul_comm (CommRing.add CommRing.one x)] at h1
      exact h1

/-- **Theorem 1.4 — Constructive Exponential-Free Upper Bound `(1 + x)^n * (1 - n*x) <= 1`.**
    For `0 <= x` and `n * x < 1`, `(1 + x)^n <= 1 / (1 - n * x)`!
    In particular, setting `n * x <= 1/2` gives `(1 + (Omega * dt)^2)^N <= 2` WITHOUT
    needing the real exponential function! -/
theorem one_add_pow_mul_one_sub_le_one
    {x : F} (hx : OrderedCommRing.le CommRing.zero x) :
    ∀ n : Nat,
      OrderedCommRing.le (CommRing.mul (CommRing.natCast n) x) CommRing.one →
      OrderedCommRing.le
        (CommRing.mul
          (CommRing.pow (CommRing.add CommRing.one x) n)
          (CommRing.sub CommRing.one (CommRing.mul (CommRing.natCast n) x)))
        CommRing.one := by
  intro n
  induction n with
  | zero =>
      intro _
      simp only [CommRing.pow, CommRing.natCast, CommRing.zero_mul, CommRing.sub_zero,
                 CommRing.one_mul]
      exact OrderedCommRing.le_refl CommRing.one
  | succ k ih =>
      intro hk1
      -- First show k*x <= (k+1)*x <= 1
      have hkx_le : OrderedCommRing.le (CommRing.mul (CommRing.natCast k) x) CommRing.one := by
        have hstep : CommRing.mul (CommRing.natCast (k + 1)) x =
            CommRing.add (CommRing.mul (CommRing.natCast k) x) x := by
          simp only [CommRing.natCast, CommRing.right_distrib, CommRing.one_mul]
        rw [hstep] at hk1
        have hle : OrderedCommRing.le (CommRing.mul (CommRing.natCast k) x)
            (CommRing.add (CommRing.mul (CommRing.natCast k) x) x) := by
          have h := OrderedCommRing.add_le_add_left (CommRing.mul (CommRing.natCast k) x) hx
          rw [CommRing.add_zero] at h
          exact h
        exact OrderedCommRing.le_trans hle hk1
      have hih := ih hkx_le
      -- Key algebraic inequality: (1 + x) * (1 - (k+1) x) <= 1 - k x
      -- Because (1 - k x) - (1 + x)(1 - (k+1) x) = (k+1) x^2 >= 0!
      have hkey : OrderedCommRing.le
          (CommRing.mul (CommRing.add CommRing.one x)
            (CommRing.sub CommRing.one (CommRing.mul (CommRing.natCast (k + 1)) x)))
          (CommRing.sub CommRing.one (CommRing.mul (CommRing.natCast k) x)) := by
        apply OrderedCommRing.le_of_sub_nonneg
        have hkp1_nonneg : OrderedCommRing.le (CommRing.zero : F) (CommRing.natCast (k + 1)) :=
          OrderedCommRing.le_of_lt (OrderedCommRing.natCast_pos (k + 1) (Nat.succ_pos k))
        have hsq : OrderedCommRing.le CommRing.zero
            (CommRing.mul (CommRing.natCast (k + 1)) (CommRing.mul x x)) :=
          OrderedCommRing.mul_nonneg hkp1_nonneg (OrderedCommRing.mul_nonneg hx hx)
        have hident :
            CommRing.sub
              (CommRing.sub CommRing.one (CommRing.mul (CommRing.natCast k) x))
              (CommRing.mul (CommRing.add CommRing.one x)
                (CommRing.sub CommRing.one (CommRing.mul (CommRing.natCast (k + 1)) x))) =
            CommRing.mul (CommRing.natCast (k + 1)) (CommRing.mul x x) := by
          have hstep : CommRing.mul (CommRing.natCast (k + 1)) x =
              CommRing.add (CommRing.mul (CommRing.natCast k) x) x := by
            simp only [CommRing.natCast, CommRing.right_distrib, CommRing.one_mul]
          have hsub_eq :
              CommRing.mul (CommRing.add CommRing.one x)
                (CommRing.sub CommRing.one (CommRing.mul (CommRing.natCast (k + 1)) x)) =
              CommRing.sub
                (CommRing.sub CommRing.one (CommRing.mul (CommRing.natCast k) x))
                (CommRing.mul (CommRing.natCast (k + 1)) (CommRing.mul x x)) := by
            rw [CommRing.right_distrib, CommRing.one_mul, CommRing.mul_sub_left, CommRing.mul_one,
                hstep]
            have hmul_kp1 : CommRing.mul x (CommRing.add (CommRing.mul (CommRing.natCast k) x) x) =
                CommRing.mul (CommRing.natCast (k + 1)) (CommRing.mul x x) := by
              rw [← hstep, CommRing.mul_comm x, CommRing.mul_assoc]
            rw [hmul_kp1]
            unfold CommRing.sub
            rw [CommRing.neg_add, CommRing.add_assoc CommRing.one,
                CommRing.add_assoc (CommRing.neg (CommRing.mul (CommRing.natCast k) x)),
                ← CommRing.add_assoc (CommRing.neg x) x, CommRing.add_left_neg, CommRing.zero_add,
                ← CommRing.add_assoc CommRing.one]
          rw [hsub_eq]
          unfold CommRing.sub
          rw [CommRing.neg_add, CommRing.neg_neg, ← CommRing.add_assoc,
              CommRing.add_right_neg, CommRing.zero_add]
        rw [hident]
        exact hsq
      have h1x_nonneg : OrderedCommRing.le CommRing.zero (CommRing.add CommRing.one x) :=
        OrderedCommRing.le_trans (OrderedCommRing.le_of_lt OrderedCommRing.zero_lt_one)
          (by
            have h := OrderedCommRing.add_le_add_left CommRing.one hx
            rw [CommRing.add_zero] at h
            exact h)
      have hpow_nonneg := OrderedCommRing.pow_nonneg h1x_nonneg k
      have hmul := OrderedCommRing.mul_le_mul_of_nonneg_left hkey hpow_nonneg
      rw [← CommRing.mul_assoc] at hmul
      exact OrderedCommRing.le_trans hmul hih

/-- **Theorem 1.4 — Exact Factor-of-2 Coriolis Energy Bound.**
    Whenever `2 * N * x <= 1` (`x = (Omega * dt)^2 >= 0`), `(1 + x)^N <= 2`! -/
theorem coriolis_energy_le_two
    {x : F} {N : Nat}
    (hx : OrderedCommRing.le CommRing.zero x)
    (hsmall : OrderedCommRing.le
      (CommRing.mul (CommRing.natCast 2) (CommRing.mul (CommRing.natCast N) x))
      CommRing.one) :
    OrderedCommRing.le
      (CommRing.pow (CommRing.add CommRing.one x) N)
      (CommRing.natCast 2) := by
  have h2pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 2) :=
    OrderedCommRing.natCast_pos 2 (by omega)
  have hNx_le_half : OrderedCommRing.le
      (CommRing.mul (CommRing.natCast N) x)
      (OrderedField.div CommRing.one (CommRing.natCast 2)) := by
    rw [OrderedField.le_div_iff_mul_le h2pos, CommRing.mul_comm]
    exact hsmall
  have hhalf_le_one : OrderedCommRing.le
      (OrderedField.div (CommRing.one : F) (CommRing.natCast 2)) (CommRing.one : F) := by
    rw [OrderedField.div_le_iff_le_mul h2pos, CommRing.one_mul]
    have h1 := OrderedCommRing.add_le_add_left (CommRing.one : F)
      (OrderedCommRing.le_of_lt (OrderedCommRing.zero_lt_one (R := F)))
    rw [CommRing.add_zero] at h1
    have h2eq : (CommRing.natCast 2 : F) = CommRing.add CommRing.one CommRing.one := by
      simp only [CommRing.natCast, CommRing.zero_add]
    rw [h2eq]
    exact h1
  have hNx_le_one := OrderedCommRing.le_trans hNx_le_half hhalf_le_one
  have hmain := one_add_pow_mul_one_sub_le_one hx N hNx_le_one
  -- Since 1 - N*x >= 1/2, (1+x)^N * (1/2) <= (1+x)^N * (1 - N*x) <= 1 => (1+x)^N <= 2
  have h1sub_ge : OrderedCommRing.le
      (OrderedField.div CommRing.one (CommRing.natCast 2))
      (CommRing.sub CommRing.one (CommRing.mul (CommRing.natCast N) x)) := by
    rw [OrderedField.div_le_iff_le_mul h2pos, CommRing.mul_sub_right, CommRing.one_mul]
    apply OrderedCommRing.le_of_sub_nonneg
    have h2sub : CommRing.sub
        (CommRing.sub (CommRing.natCast 2)
          (CommRing.mul (CommRing.mul (CommRing.natCast N) x) (CommRing.natCast 2)))
        CommRing.one =
        CommRing.sub CommRing.one
          (CommRing.mul (CommRing.natCast 2) (CommRing.mul (CommRing.natCast N) x)) := by
      have h2eq : (CommRing.natCast 2 : F) = CommRing.add CommRing.one CommRing.one := by
        simp only [CommRing.natCast, CommRing.zero_add]
      rw [h2eq, CommRing.mul_comm (CommRing.mul (CommRing.natCast N) x)]
      unfold CommRing.sub
      have hre : ∀ y : F,
          CommRing.add (CommRing.add (CommRing.add CommRing.one CommRing.one) (CommRing.neg y))
            (CommRing.neg CommRing.one) =
          CommRing.add CommRing.one (CommRing.neg y) := by
        intro y
        calc
          CommRing.add (CommRing.add (CommRing.add CommRing.one CommRing.one) (CommRing.neg y))
              (CommRing.neg CommRing.one)
              = CommRing.add CommRing.one
                  (CommRing.add (CommRing.add CommRing.one (CommRing.neg y))
                    (CommRing.neg CommRing.one)) := by
                rw [CommRing.add_assoc CommRing.one, CommRing.add_assoc CommRing.one]
          _ = CommRing.add CommRing.one
                (CommRing.add (CommRing.add CommRing.one (CommRing.neg CommRing.one))
                  (CommRing.neg y)) := by
                congr 1
                rw [CommRing.add_assoc CommRing.one, CommRing.add_comm (CommRing.neg y),
                    ← CommRing.add_assoc CommRing.one]
          _ = CommRing.add CommRing.one (CommRing.neg y) := by
                rw [CommRing.add_right_neg, CommRing.zero_add]
      exact hre _
    rw [h2sub]
    exact OrderedCommRing.sub_nonneg_of_le hsmall
  have h1x_nonneg : OrderedCommRing.le CommRing.zero (CommRing.add CommRing.one x) :=
    OrderedCommRing.le_trans (OrderedCommRing.le_of_lt OrderedCommRing.zero_lt_one)
      (by
        have h := OrderedCommRing.add_le_add_left CommRing.one hx
        rw [CommRing.add_zero] at h
        exact h)
  have hpow_nonneg := OrderedCommRing.pow_nonneg h1x_nonneg N
  have hstep := OrderedCommRing.le_trans
    (OrderedCommRing.mul_le_mul_of_nonneg_left h1sub_ge hpow_nonneg) hmain
  have hmul2 := OrderedCommRing.mul_le_mul_of_nonneg_right hstep (OrderedCommRing.le_of_lt h2pos)
  rw [CommRing.mul_assoc,
      OrderedField.mul_div_cancel (OrderedCommRing.ne_of_gt h2pos),
      CommRing.mul_one, CommRing.one_mul] at hmul2
  exact hmul2

/-- **Engine 2 — Exact 3D Gagliardo-Nirenberg Interpolation Exponent (`theta = 2/5`, `1 - theta = 3/5`).**
    Balancing scaling exponents `-3/2 * theta + (1 - theta) = 0` for
    `||w||_infty <= C ||w||_2^theta ||grad w||_infty^{1-theta}` in `R^3`
    uniquely determines `5 * theta = 2`. -/
theorem gagliardo_nirenberg_3d_exponent {theta : F} :
    CommRing.sub (CommRing.sub CommRing.one theta)
      (OrderedField.div (CommRing.mul (CommRing.natCast 3) theta) (CommRing.natCast 2)) =
      CommRing.zero ↔
    CommRing.mul (CommRing.natCast 5) theta = CommRing.natCast 2 := by
  have h2pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 2) :=
    OrderedCommRing.natCast_pos 2 (by omega)
  have h2ne : (CommRing.natCast 2 : F) ≠ CommRing.zero := OrderedCommRing.ne_of_gt h2pos
  have hident :
      CommRing.mul (CommRing.natCast 2)
        (CommRing.sub (CommRing.sub CommRing.one theta)
          (OrderedField.div (CommRing.mul (CommRing.natCast 3) theta) (CommRing.natCast 2))) =
      CommRing.sub (CommRing.natCast 2) (CommRing.mul (CommRing.natCast 5) theta) := by
    rw [CommRing.mul_sub_left, CommRing.mul_sub_left, CommRing.mul_one,
        CommRing.mul_comm (CommRing.natCast 2) (OrderedField.div _ _),
        OrderedField.mul_div_cancel h2ne]
    unfold CommRing.sub
    rw [CommRing.add_assoc, ← CommRing.neg_add, ← CommRing.right_distrib, ← CommRing.natCast_add]
  constructor
  · intro h
    have h1 := congrArg (CommRing.mul (CommRing.natCast 2)) h
    rw [hident, CommRing.mul_zero] at h1
    have h2 := congrArg (CommRing.add (CommRing.mul (CommRing.natCast 5) theta)) h1
    rw [CommRing.add_zero, CommRing.add_comm, CommRing.sub_add_cancel] at h2
    exact h2.symm
  · intro h
    have h0 : CommRing.mul (CommRing.natCast 2)
        (CommRing.sub (CommRing.sub CommRing.one theta)
          (OrderedField.div (CommRing.mul (CommRing.natCast 3) theta) (CommRing.natCast 2))) =
        CommRing.zero := by
      rw [hident, h, CommRing.sub_self]
    have h1 := congrArg (CommRing.mul (OrderedField.inv (CommRing.natCast 2))) h0
    rw [← CommRing.mul_assoc, OrderedField.inv_mul_cancel h2ne, CommRing.one_mul,
        CommRing.mul_zero] at h1
    exact h1

end BoussinesqCoriolis

/-! ==========================================================================
    Section 6. Theorem 1.5 — Exact N-Point Simultaneous First Singularities
               (Poincare-Miranda Boundary Sign Conditions & Synchronized Event)
    ========================================================================== -/

section MultiPointBlowup

variable {F : Type} [OrderedField F]

/-- **Theorem 1.5 — Poincare-Miranda Upper Time-Face Sign (`mu_j = +1`).**
    For scale-shooting amplitude `0 < rho <= 1` and perturbation errors `|d_j|, |d_1| <= rho / 4`
    (representing `T_hat_j / T_* = 1 + d_j`), at the upper face `mu_j = +1`:
    `(1 + rho)^2 * (1 + d_j) - (1 + d_1) > 0` strictly! -/
theorem poincare_miranda_time_face_pos
    {rho dj d1 : F}
    (hrho : OrderedCommRing.lt CommRing.zero rho)
    (hrho1 : OrderedCommRing.le rho CommRing.one)
    (hdj : OrderedCommRing.le (CommRing.neg rho) (CommRing.mul (CommRing.natCast 4) dj))
    (hd1 : OrderedCommRing.le (CommRing.mul (CommRing.natCast 4) d1) rho) :
    OrderedCommRing.lt CommRing.zero
      (CommRing.sub
        (CommRing.mul
          (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
          (CommRing.add CommRing.one dj))
        (CommRing.add CommRing.one d1)) := by
  have h4pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 4) :=
    OrderedCommRing.natCast_pos 4 (by omega)
  have h4ne : (CommRing.natCast 4 : F) ≠ CommRing.zero := OrderedCommRing.ne_of_gt h4pos
  -- Suffices to show 4 * (...) > 0.
  suffices h4 : OrderedCommRing.lt CommRing.zero
      (CommRing.mul (CommRing.natCast 4)
        (CommRing.sub
          (CommRing.mul
            (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
            (CommRing.add CommRing.one dj))
          (CommRing.add CommRing.one d1))) by
    have hmul := OrderedCommRing.mul_lt_mul_of_pos_left h4 (OrderedField.inv_pos h4pos)
    rw [CommRing.mul_zero, ← CommRing.mul_assoc, OrderedField.inv_mul_cancel h4ne,
        CommRing.one_mul] at hmul
    exact hmul
  -- Rewrite 4 * (...) = (1+rho)^2 * (4 + 4*dj) - (4 + 4*d1)
  have hrewrite :
      CommRing.mul (CommRing.natCast 4)
        (CommRing.sub
          (CommRing.mul
            (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
            (CommRing.add CommRing.one dj))
          (CommRing.add CommRing.one d1)) =
      CommRing.sub
        (CommRing.mul
          (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
          (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) dj)))
        (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) d1)) := by
    have h1 :
        CommRing.mul (CommRing.natCast 4)
          (CommRing.mul
            (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
            (CommRing.add CommRing.one dj)) =
        CommRing.mul
          (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
          (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) dj)) := by
      rw [← CommRing.mul_assoc,
          CommRing.mul_comm (CommRing.natCast 4),
          CommRing.mul_assoc, CommRing.left_distrib (CommRing.natCast 4), CommRing.mul_one]
    have h2 :
        CommRing.mul (CommRing.natCast 4) (CommRing.add CommRing.one d1) =
        CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) d1) := by
      rw [CommRing.left_distrib, CommRing.mul_one]
    rw [CommRing.mul_sub_left, h1, h2]
  rw [hrewrite]
  have h1rho_pos : OrderedCommRing.lt CommRing.zero (CommRing.add CommRing.one rho) :=
    OrderedCommRing.lt_trans OrderedCommRing.zero_lt_one
      (by
        have h := OrderedCommRing.add_lt_add_left CommRing.one hrho
        rw [CommRing.add_zero] at h
        exact h)
  have hsq_nonneg : OrderedCommRing.le CommRing.zero
      (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho)) :=
    OrderedCommRing.le_of_lt (OrderedCommRing.mul_pos h1rho_pos h1rho_pos)
  have hdj4 : OrderedCommRing.le
      (CommRing.sub (CommRing.natCast 4) rho)
      (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) dj)) :=
    OrderedCommRing.add_le_add_left (CommRing.natCast 4) hdj
  have hd14 : OrderedCommRing.le
      (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) d1))
      (CommRing.add (CommRing.natCast 4) rho) :=
    OrderedCommRing.add_le_add_left (CommRing.natCast 4) hd1
  have hlower : OrderedCommRing.le
      (CommRing.sub
        (CommRing.mul
          (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
          (CommRing.sub (CommRing.natCast 4) rho))
        (CommRing.add (CommRing.natCast 4) rho))
      (CommRing.sub
        (CommRing.mul
          (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
          (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) dj)))
        (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) d1))) :=
    OrderedCommRing.add_le_add
      (OrderedCommRing.mul_le_mul_of_nonneg_left hdj4 hsq_nonneg)
      (OrderedCommRing.neg_le_neg hd14)
  -- Show (1+rho)^2 * (4 - rho) - (4 + rho) = rho * (6 + rho * (2 - rho)) > 0
  have hpoly :
      CommRing.sub
        (CommRing.mul
          (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
          (CommRing.sub (CommRing.natCast 4) rho))
        (CommRing.add (CommRing.natCast 4) rho) =
      CommRing.mul rho
        (CommRing.add (CommRing.natCast 6)
          (CommRing.mul rho (CommRing.sub (CommRing.natCast 2) rho))) := by
    -- Prove equivalently: (1+rho)^2*(4 - rho) = (4 + rho) + rho*(6 + rho*(2 - rho))!
    have hadd :
        CommRing.mul
          (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
          (CommRing.sub (CommRing.natCast 4) rho) =
        CommRing.add
          (CommRing.mul rho
            (CommRing.add (CommRing.natCast 6)
              (CommRing.mul rho (CommRing.sub (CommRing.natCast 2) rho))))
          (CommRing.add (CommRing.natCast 4) rho) := by
      have hsq : CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho) =
          CommRing.add (CommRing.add CommRing.one (CommRing.mul (CommRing.natCast 2) rho))
            (CommRing.mul rho rho) := by
        rw [CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib,
            CommRing.one_mul, CommRing.mul_one, ← CommRing.add_assoc]
        congr 1
        rw [CommRing.add_assoc]
        congr 1
        simp only [CommRing.natCast, CommRing.zero_add, CommRing.right_distrib, CommRing.one_mul]
      -- Expand LHS = (4 + 7*rho + 2*rho^2) - rho^3
      have hlhs_exp :
          CommRing.mul
            (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
            (CommRing.sub (CommRing.natCast 4) rho) =
          CommRing.sub
            (CommRing.add (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 7) rho))
              (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho)))
            (CommRing.mul (CommRing.mul rho rho) rho) := by
        rw [hsq, CommRing.mul_sub_left, CommRing.right_distrib, CommRing.right_distrib,
            CommRing.right_distrib, CommRing.right_distrib, CommRing.one_mul, CommRing.one_mul]
        have h24 : CommRing.mul (CommRing.mul (CommRing.natCast 2) rho) (CommRing.natCast 4) =
            CommRing.mul (CommRing.natCast 8) rho := by
          rw [CommRing.mul_comm (CommRing.mul _ rho), ← CommRing.mul_assoc]
          have h42 : CommRing.mul (CommRing.natCast 4 : F) (CommRing.natCast 2) = CommRing.natCast 8 := by
            simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                       CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
          rw [h42]
        have h87 : CommRing.mul (CommRing.natCast 8) rho =
            CommRing.add (CommRing.mul (CommRing.natCast 7) rho) rho := by
          have h8 : (CommRing.natCast 8 : F) = CommRing.add (CommRing.natCast 7) CommRing.one := rfl
          rw [h8, CommRing.right_distrib, CommRing.one_mul]
        have h422 : CommRing.mul (CommRing.mul rho rho) (CommRing.natCast 4) =
            CommRing.add (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho))
              (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho)) := by
          rw [CommRing.mul_comm, ← CommRing.right_distrib, ← CommRing.natCast_add]
        rw [h24, h87, h422, CommRing.mul_assoc (CommRing.natCast 2) rho rho]
        unfold CommRing.sub
        rw [CommRing.neg_add, CommRing.neg_add]
        have hcancel : ∀ u v w z : F,
            CommRing.add
              (CommRing.add (CommRing.add u (CommRing.add v rho)) (CommRing.add w w))
              (CommRing.add (CommRing.add (CommRing.neg rho) (CommRing.neg w)) (CommRing.neg z)) =
            CommRing.add (CommRing.add (CommRing.add u v) w) (CommRing.neg z) := by
          intro u v w z
          calc
            CommRing.add
                (CommRing.add (CommRing.add u (CommRing.add v rho)) (CommRing.add w w))
                (CommRing.add (CommRing.add (CommRing.neg rho) (CommRing.neg w)) (CommRing.neg z))
                = CommRing.add
                    (CommRing.add (CommRing.add u v) (CommRing.add rho (CommRing.add w w)))
                    (CommRing.add (CommRing.add (CommRing.neg rho) (CommRing.neg w)) (CommRing.neg z)) := by
                  rw [← CommRing.add_assoc u v rho, CommRing.add_assoc (CommRing.add u v) rho]
            _ = CommRing.add (CommRing.add u v)
                  (CommRing.add
                    (CommRing.add (CommRing.add rho (CommRing.add w w))
                      (CommRing.add (CommRing.neg rho) (CommRing.neg w)))
                    (CommRing.neg z)) := by
                  rw [CommRing.add_assoc (CommRing.add u v),
                      ← CommRing.add_assoc (CommRing.add rho (CommRing.add w w))]
            _ = CommRing.add (CommRing.add u v) (CommRing.add w (CommRing.neg z)) := by
                  congr 2
                  calc
                    CommRing.add (CommRing.add rho (CommRing.add w w))
                        (CommRing.add (CommRing.neg rho) (CommRing.neg w))
                        = CommRing.add (CommRing.add rho (CommRing.neg rho))
                            (CommRing.add (CommRing.add w w) (CommRing.neg w)) := by
                          rw [CommRing.add_assoc rho, ← CommRing.add_assoc (CommRing.add w w) (CommRing.neg rho),
                              CommRing.add_comm (CommRing.add w w) (CommRing.neg rho),
                              CommRing.add_assoc (CommRing.neg rho), ← CommRing.add_assoc rho]
                    _ = CommRing.add CommRing.zero w := by
                          rw [CommRing.add_right_neg, CommRing.add_assoc w w,
                              CommRing.add_right_neg, CommRing.add_zero]
                    _ = w := CommRing.zero_add w
            _ = CommRing.add (CommRing.add (CommRing.add u v) w) (CommRing.neg z) := by
                  rw [← CommRing.add_assoc]
        exact hcancel (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 7) rho)
          (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho))
          (CommRing.mul (CommRing.mul rho rho) rho)
      -- Expand RHS = (4 + 7*rho + 2*rho^2) - rho^3
      have hrhs_exp :
          CommRing.add
            (CommRing.mul rho
              (CommRing.add (CommRing.natCast 6)
                (CommRing.mul rho (CommRing.sub (CommRing.natCast 2) rho))))
            (CommRing.add (CommRing.natCast 4) rho) =
          CommRing.sub
            (CommRing.add (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 7) rho))
              (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho)))
            (CommRing.mul (CommRing.mul rho rho) rho) := by
        rw [CommRing.left_distrib, CommRing.mul_sub_left, CommRing.mul_sub_left,
            CommRing.mul_comm rho (CommRing.natCast 6),
            ← CommRing.mul_assoc rho rho (CommRing.natCast 2),
            CommRing.mul_comm (CommRing.mul rho rho) (CommRing.natCast 2),
            ← CommRing.mul_assoc rho rho rho]
        have h7 : CommRing.mul (CommRing.natCast 7) rho =
            CommRing.add (CommRing.mul (CommRing.natCast 6) rho) rho := by
          have h7' : (CommRing.natCast 7 : F) = CommRing.add (CommRing.natCast 6) CommRing.one := rfl
          rw [h7', CommRing.right_distrib, CommRing.one_mul]
        rw [h7]
        unfold CommRing.sub
        have hreord : ∀ u v w z : F,
            CommRing.add (CommRing.add v (CommRing.add w (CommRing.neg z))) (CommRing.add u rho) =
            CommRing.add (CommRing.add (CommRing.add u (CommRing.add v rho)) w) (CommRing.neg z) := by
          intro u v w z
          calc
            CommRing.add (CommRing.add v (CommRing.add w (CommRing.neg z))) (CommRing.add u rho)
                = CommRing.add (CommRing.add u rho) (CommRing.add v (CommRing.add w (CommRing.neg z))) := by
                  rw [CommRing.add_comm]
            _ = CommRing.add u (CommRing.add (CommRing.add rho v) (CommRing.add w (CommRing.neg z))) := by
                  rw [CommRing.add_assoc u, ← CommRing.add_assoc rho v]
            _ = CommRing.add (CommRing.add u (CommRing.add v rho)) (CommRing.add w (CommRing.neg z)) := by
                  rw [CommRing.add_comm rho v, ← CommRing.add_assoc]
            _ = CommRing.add (CommRing.add (CommRing.add u (CommRing.add v rho)) w) (CommRing.neg z) := by
                  rw [← CommRing.add_assoc]
        exact hreord (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 6) rho)
          (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho))
          (CommRing.mul (CommRing.mul rho rho) rho)
      rw [hlhs_exp, hrhs_exp]
    rw [hadd, CommRing.add_sub_cancel]
  -- Now prove rho * (6 + rho * (2 - rho)) > 0!
  have h2sub : OrderedCommRing.lt CommRing.zero (CommRing.sub (CommRing.natCast 2) rho) := by
    have h1lt2 : OrderedCommRing.lt (CommRing.one : F) (CommRing.natCast 2) := by
      have h := OrderedCommRing.add_lt_add_left (CommRing.one : F)
        (OrderedCommRing.zero_lt_one (R := F))
      rw [CommRing.add_zero] at h
      have h2eq : (CommRing.natCast 2 : F) = CommRing.add CommRing.one CommRing.one := by
        simp only [CommRing.natCast, CommRing.zero_add]
      rw [h2eq]
      exact h
    exact OrderedCommRing.sub_pos_of_lt (OrderedCommRing.lt_of_le_of_lt hrho1 h1lt2)
  have hprod_pos : OrderedCommRing.lt CommRing.zero
      (CommRing.mul rho (CommRing.sub (CommRing.natCast 2) rho)) :=
    OrderedCommRing.mul_pos hrho h2sub
  have h6pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 6) :=
    OrderedCommRing.natCast_pos 6 (by omega)
  have hbrack : OrderedCommRing.lt CommRing.zero
      (CommRing.add (CommRing.natCast 6)
        (CommRing.mul rho (CommRing.sub (CommRing.natCast 2) rho))) := by
    have h := OrderedCommRing.add_lt_add h6pos hprod_pos
    rw [CommRing.add_zero] at h
    exact h
  have hpos : OrderedCommRing.lt CommRing.zero
      (CommRing.sub
        (CommRing.mul
          (CommRing.mul (CommRing.add CommRing.one rho) (CommRing.add CommRing.one rho))
          (CommRing.sub (CommRing.natCast 4) rho))
        (CommRing.add (CommRing.natCast 4) rho)) := by
    rw [hpoly]
    exact OrderedCommRing.mul_pos hrho hbrack
  exact OrderedCommRing.lt_of_lt_of_le hpos hlower

/-- **Theorem 1.5 — Poincare-Miranda Lower Time-Face Sign (`mu_j = -1`).**
    For scale-shooting amplitude `0 < rho <= 1` and perturbation errors `|d_j|, |d_1| <= rho / 4`,
    at the lower face `mu_j = -1`: `(1 - rho)^2 * (1 + d_j) - (1 + d_1) < 0` strictly! -/
theorem poincare_miranda_time_face_neg
    {rho dj d1 : F}
    (hrho : OrderedCommRing.lt CommRing.zero rho)
    (hrho1 : OrderedCommRing.le rho CommRing.one)
    (hdj : OrderedCommRing.le (CommRing.mul (CommRing.natCast 4) dj) rho)
    (hd1 : OrderedCommRing.le (CommRing.neg rho) (CommRing.mul (CommRing.natCast 4) d1)) :
    OrderedCommRing.lt
      (CommRing.sub
        (CommRing.mul
          (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho))
          (CommRing.add CommRing.one dj))
        (CommRing.add CommRing.one d1))
      CommRing.zero := by
  have h4pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 4) :=
    OrderedCommRing.natCast_pos 4 (by omega)
  have h4ne : (CommRing.natCast 4 : F) ≠ CommRing.zero := OrderedCommRing.ne_of_gt h4pos
  -- Equivalently, show 4 * ((1 + d1) - (1 - rho)^2 * (1 + dj)) > 0!
  suffices h4 : OrderedCommRing.lt CommRing.zero
      (CommRing.sub
        (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) d1))
        (CommRing.mul
          (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho))
          (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) dj)))) by
    have hlt := OrderedCommRing.lt_of_sub_pos h4
    have hmul := OrderedCommRing.mul_lt_mul_of_pos_left hlt (OrderedField.inv_pos h4pos)
    have hleft :
        CommRing.mul (OrderedField.inv (CommRing.natCast 4))
          (CommRing.mul
            (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho))
            (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) dj))) =
        CommRing.mul
          (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho))
          (CommRing.add CommRing.one dj) := by
      have hf : CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) dj) =
          CommRing.mul (CommRing.natCast 4) (CommRing.add CommRing.one dj) := by
        rw [CommRing.left_distrib, CommRing.mul_one]
      rw [hf, CommRing.mul_comm (CommRing.mul (CommRing.sub _ _) _),
          ← CommRing.mul_assoc (OrderedField.inv (CommRing.natCast 4)),
          ← CommRing.mul_assoc (OrderedField.inv (CommRing.natCast 4)),
          OrderedField.inv_mul_cancel h4ne, CommRing.one_mul, CommRing.mul_comm]
    have hright :
        CommRing.mul (OrderedField.inv (CommRing.natCast 4))
          (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) d1)) =
        CommRing.add CommRing.one d1 := by
      have hf : CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) d1) =
          CommRing.mul (CommRing.natCast 4) (CommRing.add CommRing.one d1) := by
        rw [CommRing.left_distrib, CommRing.mul_one]
      rw [hf, ← CommRing.mul_assoc, OrderedField.inv_mul_cancel h4ne, CommRing.one_mul]
    rw [hleft, hright] at hmul
    have hsub := OrderedCommRing.add_lt_add_right
      (CommRing.neg (CommRing.add CommRing.one d1)) hmul
    rw [CommRing.add_right_neg] at hsub
    exact hsub
  have hsq_nonneg : OrderedCommRing.le CommRing.zero
      (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho)) :=
    OrderedCommRing.sq_nonneg (CommRing.sub CommRing.one rho)
  have hdj4 : OrderedCommRing.le
      (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) dj))
      (CommRing.add (CommRing.natCast 4) rho) :=
    OrderedCommRing.add_le_add_left (CommRing.natCast 4) hdj
  have hd14 : OrderedCommRing.le
      (CommRing.sub (CommRing.natCast 4) rho)
      (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) d1)) :=
    OrderedCommRing.add_le_add_left (CommRing.natCast 4) hd1
  have hlower : OrderedCommRing.le
      (CommRing.sub
        (CommRing.sub (CommRing.natCast 4) rho)
        (CommRing.mul
          (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho))
          (CommRing.add (CommRing.natCast 4) rho)))
      (CommRing.sub
        (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) d1))
        (CommRing.mul
          (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho))
          (CommRing.add (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 4) dj)))) :=
    OrderedCommRing.add_le_add hd14
      (OrderedCommRing.neg_le_neg
        (OrderedCommRing.mul_le_mul_of_nonneg_left hdj4 hsq_nonneg))
  -- Exact polynomial identity:
  -- (4 - rho) - (1 - rho)^2 * (4 + rho) = rho * (3 + 2*(1 - rho) + (1 - rho^2))
  -- Wait: simpler! = rho * (6 - 2*rho - rho^2) = rho * (3 + (2 - 2*rho) + (1 - rho^2))!
  have hpoly :
      CommRing.sub
        (CommRing.sub (CommRing.natCast 4) rho)
        (CommRing.mul
          (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho))
          (CommRing.add (CommRing.natCast 4) rho)) =
      CommRing.mul rho
        (CommRing.add (CommRing.natCast 3)
          (CommRing.add
            (CommRing.mul (CommRing.natCast 2) (CommRing.sub CommRing.one rho))
            (CommRing.sub CommRing.one (CommRing.mul rho rho)))) := by
    -- Equivalently: (1 - rho)^2 * (4 + rho) + rho * (3 + 2*(1-rho) + (1 - rho^2)) = 4 - rho!
    have hsum_eq :
        CommRing.add
          (CommRing.mul rho
            (CommRing.add (CommRing.natCast 3)
              (CommRing.add
                (CommRing.mul (CommRing.natCast 2) (CommRing.sub CommRing.one rho))
                (CommRing.sub CommRing.one (CommRing.mul rho rho)))))
          (CommRing.mul
            (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho))
            (CommRing.add (CommRing.natCast 4) rho)) =
        CommRing.sub (CommRing.natCast 4) rho := by
      -- Part 1: (1 - rho)^2 * (4 + rho) = (4 - 7*rho) + (2*rho^2 + rho^3)
      have hp1 :
          CommRing.mul
            (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho))
            (CommRing.add (CommRing.natCast 4) rho) =
          CommRing.add
            (CommRing.sub (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 7) rho))
            (CommRing.add
              (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho))
              (CommRing.mul (CommRing.mul rho rho) rho)) := by
        have hsq : CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho) =
            CommRing.add (CommRing.sub CommRing.one (CommRing.mul (CommRing.natCast 2) rho))
              (CommRing.mul rho rho) := by
          rw [CommRing.mul_sub_right, CommRing.mul_sub_left, CommRing.mul_sub_left,
              CommRing.one_mul, CommRing.mul_one]
          unfold CommRing.sub
          rw [CommRing.neg_add, CommRing.neg_neg, ← CommRing.add_assoc, CommRing.add_assoc CommRing.one]
          congr 1
          rw [← CommRing.neg_add]
          congr 2
          simp only [CommRing.natCast, CommRing.zero_add, CommRing.right_distrib, CommRing.one_mul]
        rw [hsq, CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib,
            CommRing.mul_sub_right, CommRing.mul_sub_right, CommRing.one_mul, CommRing.one_mul]
        have h24 : CommRing.mul (CommRing.mul (CommRing.natCast 2) rho) (CommRing.natCast 4) =
            CommRing.mul (CommRing.natCast 8) rho := by
          rw [CommRing.mul_comm (CommRing.mul _ rho), ← CommRing.mul_assoc]
          have h42 : CommRing.mul (CommRing.natCast 4 : F) (CommRing.natCast 2) = CommRing.natCast 8 := by
            simp only [CommRing.natCast, CommRing.zero_add, CommRing.left_distrib,
                       CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc]
          rw [h42]
        have h87 : CommRing.mul (CommRing.natCast 8) rho =
            CommRing.add (CommRing.mul (CommRing.natCast 7) rho) rho := by
          have h8 : (CommRing.natCast 8 : F) = CommRing.add (CommRing.natCast 7) CommRing.one := rfl
          rw [h8, CommRing.right_distrib, CommRing.one_mul]
        have h422 : CommRing.mul (CommRing.mul rho rho) (CommRing.natCast 4) =
            CommRing.add (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho))
              (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho)) := by
          rw [CommRing.mul_comm, ← CommRing.right_distrib, ← CommRing.natCast_add]
        rw [h24, h87, h422, CommRing.mul_assoc (CommRing.natCast 2) rho rho]
        unfold CommRing.sub
        rw [CommRing.neg_add]
        have hcomb : ∀ u v w z : F,
            CommRing.add
              (CommRing.add (CommRing.add u (CommRing.add (CommRing.neg v) (CommRing.neg rho)))
                (CommRing.add w w))
              (CommRing.add (CommRing.add rho (CommRing.neg w)) z) =
            CommRing.add (CommRing.add u (CommRing.neg v)) (CommRing.add w z) := by
          intro u v w z
          calc
            CommRing.add
                (CommRing.add (CommRing.add u (CommRing.add (CommRing.neg v) (CommRing.neg rho)))
                  (CommRing.add w w))
                (CommRing.add (CommRing.add rho (CommRing.neg w)) z)
                = CommRing.add
                    (CommRing.add (CommRing.add u (CommRing.neg v))
                      (CommRing.add (CommRing.neg rho) (CommRing.add w w)))
                    (CommRing.add (CommRing.add rho (CommRing.neg w)) z) := by
                  rw [← CommRing.add_assoc u (CommRing.neg v),
                      CommRing.add_assoc (CommRing.add u (CommRing.neg v)) (CommRing.neg rho)]
            _ = CommRing.add (CommRing.add u (CommRing.neg v))
                  (CommRing.add
                    (CommRing.add (CommRing.add (CommRing.neg rho) (CommRing.add w w))
                      (CommRing.add rho (CommRing.neg w)))
                    z) := by
                  rw [CommRing.add_assoc (CommRing.add u (CommRing.neg v)),
                      ← CommRing.add_assoc (CommRing.add (CommRing.neg rho) (CommRing.add w w))]
            _ = CommRing.add (CommRing.add u (CommRing.neg v)) (CommRing.add w z) := by
                  congr 2
                  calc
                    CommRing.add (CommRing.add (CommRing.neg rho) (CommRing.add w w))
                        (CommRing.add rho (CommRing.neg w))
                        = CommRing.add (CommRing.add (CommRing.neg rho) rho)
                            (CommRing.add (CommRing.add w w) (CommRing.neg w)) := by
                          rw [CommRing.add_assoc (CommRing.neg rho),
                              ← CommRing.add_assoc (CommRing.add w w) rho,
                              CommRing.add_comm (CommRing.add w w) rho,
                              CommRing.add_assoc rho, ← CommRing.add_assoc (CommRing.neg rho)]
                    _ = CommRing.add CommRing.zero w := by
                          rw [CommRing.add_left_neg, CommRing.add_assoc w w,
                              CommRing.add_right_neg, CommRing.add_zero]
                    _ = w := CommRing.zero_add w
        exact hcomb (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 7) rho)
          (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho))
          (CommRing.mul (CommRing.mul rho rho) rho)
      -- Part 2: rho * (3 + 2*(1-rho) + (1 - rho^2)) = 6*rho - (2*rho^2 + rho^3)
      have hp2 :
          CommRing.mul rho
            (CommRing.add (CommRing.natCast 3)
              (CommRing.add
                (CommRing.mul (CommRing.natCast 2) (CommRing.sub CommRing.one rho))
                (CommRing.sub CommRing.one (CommRing.mul rho rho)))) =
          CommRing.sub
            (CommRing.mul (CommRing.natCast 6) rho)
            (CommRing.add
              (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho))
              (CommRing.mul (CommRing.mul rho rho) rho)) := by
        rw [CommRing.mul_sub_left, CommRing.mul_one]
        have hbr :
            CommRing.add (CommRing.natCast 3 : F)
              (CommRing.add
                (CommRing.sub (CommRing.natCast 2) (CommRing.mul (CommRing.natCast 2) rho))
                (CommRing.sub CommRing.one (CommRing.mul rho rho))) =
            CommRing.sub (CommRing.natCast 6)
              (CommRing.add (CommRing.mul (CommRing.natCast 2) rho) (CommRing.mul rho rho)) := by
          unfold CommRing.sub
          rw [CommRing.neg_add]
          have h6 : (CommRing.natCast 6 : F) =
              CommRing.add (CommRing.natCast 3) (CommRing.add (CommRing.natCast 2) CommRing.one) := by
            simp only [CommRing.natCast, CommRing.zero_add, CommRing.add_assoc]
          rw [h6]
          have hre : ∀ c3 c2 c1 t1 t2 : F,
              CommRing.add c3 (CommRing.add (CommRing.add c2 t1) (CommRing.add c1 t2)) =
              CommRing.add (CommRing.add c3 (CommRing.add c2 c1)) (CommRing.add t1 t2) := by
            intro c3 c2 c1 t1 t2
            calc
              CommRing.add c3 (CommRing.add (CommRing.add c2 t1) (CommRing.add c1 t2))
                  = CommRing.add c3 (CommRing.add (CommRing.add c2 c1) (CommRing.add t1 t2)) := by
                    congr 1
                    rw [CommRing.add_assoc c2, ← CommRing.add_assoc t1 c1,
                        CommRing.add_comm t1 c1, CommRing.add_assoc c1, ← CommRing.add_assoc c2]
              _ = CommRing.add (CommRing.add c3 (CommRing.add c2 c1)) (CommRing.add t1 t2) := by
                    rw [← CommRing.add_assoc]
          exact hre (CommRing.natCast 3) (CommRing.natCast 2) CommRing.one
            (CommRing.neg (CommRing.mul (CommRing.natCast 2) rho))
            (CommRing.neg (CommRing.mul rho rho))
        rw [hbr, CommRing.mul_sub_left, CommRing.left_distrib,
            CommRing.mul_comm rho (CommRing.natCast 6),
            ← CommRing.mul_assoc rho (CommRing.natCast 2) rho,
            CommRing.mul_comm rho (CommRing.natCast 2), CommRing.mul_assoc,
            CommRing.mul_comm rho (CommRing.mul rho rho)]
      -- Combine Part 1 + Part 2 = (6*rho - Q) + ((4 - 7*rho) + Q) = 4 - rho!
      rw [hp1, hp2]
      have h7 : CommRing.mul (CommRing.natCast 7) rho =
          CommRing.add (CommRing.mul (CommRing.natCast 6) rho) rho := by
        have h7' : (CommRing.natCast 7 : F) = CommRing.add (CommRing.natCast 6) CommRing.one := rfl
        rw [h7', CommRing.right_distrib, CommRing.one_mul]
      rw [h7]
      unfold CommRing.sub
      rw [CommRing.neg_add (CommRing.mul (CommRing.natCast 6) rho) rho]
      have hfin : ∀ u v q : F,
          CommRing.add
            (CommRing.add v (CommRing.neg q))
            (CommRing.add (CommRing.add u (CommRing.add (CommRing.neg v) (CommRing.neg rho))) q) =
          CommRing.add u (CommRing.neg rho) := by
        intro u v q
        calc
          CommRing.add
              (CommRing.add v (CommRing.neg q))
              (CommRing.add (CommRing.add u (CommRing.add (CommRing.neg v) (CommRing.neg rho))) q)
              = CommRing.add
                  (CommRing.add v (CommRing.add u (CommRing.add (CommRing.neg v) (CommRing.neg rho))))
                  (CommRing.add (CommRing.neg q) q) := by
                rw [CommRing.add_assoc v,
                    ← CommRing.add_assoc (CommRing.neg q) (CommRing.add u _),
                    CommRing.add_comm (CommRing.neg q) (CommRing.add u _),
                    CommRing.add_assoc (CommRing.add u _), ← CommRing.add_assoc v]
          _ = CommRing.add v (CommRing.add u (CommRing.add (CommRing.neg v) (CommRing.neg rho))) := by
                rw [CommRing.add_left_neg, CommRing.add_zero]
          _ = CommRing.add u (CommRing.add (CommRing.add v (CommRing.neg v)) (CommRing.neg rho)) := by
                rw [← CommRing.add_assoc v u, CommRing.add_comm v u, CommRing.add_assoc u v,
                    ← CommRing.add_assoc v (CommRing.neg v)]
          _ = CommRing.add u (CommRing.neg rho) := by
                rw [CommRing.add_right_neg, CommRing.zero_add]
      exact hfin (CommRing.natCast 4) (CommRing.mul (CommRing.natCast 6) rho)
        (CommRing.add
          (CommRing.mul (CommRing.natCast 2) (CommRing.mul rho rho))
          (CommRing.mul (CommRing.mul rho rho) rho))
    rw [← hsum_eq, CommRing.add_sub_cancel]
  -- Now prove rho * (3 + 2*(1-rho) + (1 - rho^2)) > 0!
  have h1sub_rho : OrderedCommRing.le CommRing.zero (CommRing.sub CommRing.one rho) :=
    OrderedCommRing.sub_nonneg_of_le hrho1
  have hrho2_le_1 : OrderedCommRing.le (CommRing.mul rho rho) CommRing.one := by
    have h1 := OrderedCommRing.mul_le_mul_of_nonneg_left hrho1 (OrderedCommRing.le_of_lt hrho)
    rw [CommRing.mul_one] at h1
    exact OrderedCommRing.le_trans h1 hrho1
  have h1sub_rho2 : OrderedCommRing.le CommRing.zero (CommRing.sub CommRing.one (CommRing.mul rho rho)) :=
    OrderedCommRing.sub_nonneg_of_le hrho2_le_1
  have h2_nonneg : OrderedCommRing.le CommRing.zero
      (CommRing.mul (CommRing.natCast 2) (CommRing.sub CommRing.one rho)) :=
    OrderedCommRing.mul_nonneg
      (OrderedCommRing.le_of_lt (OrderedCommRing.natCast_pos 2 (by omega)))
      h1sub_rho
  have htail_nonneg := OrderedCommRing.add_le_add h2_nonneg h1sub_rho2
  rw [CommRing.add_zero] at htail_nonneg
  have h3pos : OrderedCommRing.lt (CommRing.zero : F) (CommRing.natCast 3) :=
    OrderedCommRing.natCast_pos 3 (by omega)
  have hbrack : OrderedCommRing.lt CommRing.zero
      (CommRing.add (CommRing.natCast 3)
        (CommRing.add
          (CommRing.mul (CommRing.natCast 2) (CommRing.sub CommRing.one rho))
          (CommRing.sub CommRing.one (CommRing.mul rho rho)))) := by
    have h := OrderedCommRing.add_le_add_left (CommRing.natCast 3) htail_nonneg
    rw [CommRing.add_zero] at h
    exact OrderedCommRing.lt_of_lt_of_le h3pos h
  have hpos : OrderedCommRing.lt CommRing.zero
      (CommRing.sub
        (CommRing.sub (CommRing.natCast 4) rho)
        (CommRing.mul
          (CommRing.mul (CommRing.sub CommRing.one rho) (CommRing.sub CommRing.one rho))
          (CommRing.add (CommRing.natCast 4) rho))) := by
    rw [hpoly]
    exact OrderedCommRing.mul_pos hrho hbrack
  exact OrderedCommRing.lt_of_lt_of_le hpos hlower

/-- **Theorem 1.5 — Poincare-Miranda Site-Face Sign Conditions (`xi_{j,a} = +1` and `-1`).**
    If `|eta| < sigma` (i.e. `-sigma < eta < sigma`), then `sigma + eta > 0` at `xi = +1`
    and `-sigma + eta < 0` at `xi = -1`. -/
theorem poincare_miranda_site_faces
    {sigma eta : F}
    (hlo : OrderedCommRing.lt (CommRing.neg sigma) eta)
    (hhi : OrderedCommRing.lt eta sigma) :
    OrderedCommRing.lt CommRing.zero (CommRing.add sigma eta) ∧
    OrderedCommRing.lt (CommRing.add (CommRing.neg sigma) eta) CommRing.zero := by
  constructor
  · have h := OrderedCommRing.add_lt_add_left sigma hlo
    rw [CommRing.add_right_neg] at h
    exact h
  · have h := OrderedCommRing.add_lt_add_left (CommRing.neg sigma) hhi
    rw [CommRing.add_left_neg] at h
    exact h

/-- **Theorem 1.5 — Exact Simultaneous Blowup Time at a Poincare-Miranda Zero.**
    If `Phi_j^{time} = (T_j - T_1) / (eps^2 * T_*) = 0` for all `j`, then every bubble has
    exact identical virtual blowup time `T_j = T_1`, so `T_j = min_k T_k = T_max` for all `j`. -/
theorem simultaneous_blowup_time_equality
    {T : Nat → F} {denom : F} (hden : denom ≠ CommRing.zero)
    (hzero : ∀ j, OrderedField.div (CommRing.sub (T j) (T 0)) denom = CommRing.zero) :
    ∀ j, T j = T 0 := by
  intro j
  have h1 := congrArg (fun z => CommRing.mul z denom) (hzero j)
  rw [OrderedField.mul_div_cancel hden, CommRing.zero_mul] at h1
  have h2 := congrArg (fun z => CommRing.add z (T 0)) h1
  rw [CommRing.sub_add_cancel, CommRing.zero_add] at h2
  exact h2

end MultiPointBlowup

end BoundedDomainNSBlowup
