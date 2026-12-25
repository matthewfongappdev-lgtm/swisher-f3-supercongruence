import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

namespace P070

/-- The sum through index m. The reciprocal of (-1)^k equals (-1)^k. -/
noncomputable def S (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1),
    (-1 : ℚ)^k * (8 * (k : ℚ) + 1) *
      ((ascPochhammer ℚ k).eval (1 / 4))^3 / (k.factorial : ℚ)^3

/-- Natural division gives the two floor indices in the recurrence. -/
noncomputable def D (p r : ℕ) : ℚ :=
  S (p^r / 4) - (p : ℚ)^2 * S (p^(r - 2) / 4)

def exponent (r : ℕ) : ℕ := if Even r then 3 * r - 2 else r

lemma exponent_even (r : ℕ) (hr : Even r) (hr2 : 2 ≤ r) :
    ((exponent r : ℕ) : ℤ) = 3*(r:ℤ) - 2 := by
  unfold exponent
  rw [if_pos hr]
  omega

lemma exponent_odd (r : ℕ) (hr : ¬ Even r) : ((exponent r : ℕ) : ℤ) = (r:ℤ) := by
  unfold exponent
  rw [if_neg hr]

/-- Cleared polynomial identity for the telescoping certificate of Lemma 1. -/
lemma certificate (a j k : ℚ) :
    (a+2*k) * (j*(2*a+j-1+k)*(a+j-1-k) + (j-k)*(2*a+j-1)*(a+j+k)) =
    (2*(a+j)-1) * ((j-k)*(a+k)*(2*a+j-1+k) + k*(a+j+k)*(a+j-1-k)) := by
  ring

/-- The descent preserves the sign of each node. -/
lemma descent_sign (p j : ℕ) (hp : p % 4 = 3) :
    (-1 : ℚ)^((p^2-1)/4 + p^2*j) = (-1 : ℚ)^j := by
  obtain ⟨n, hn⟩ : ∃ n, p^2 = 8*n+1 := by
    refine ⟨2*(p/4)^2 + 3*(p/4) + 1, ?_⟩
    calc
      p^2 = (4*(p/4)+3)^2 := congrArg (fun x : ℕ => x^2) (by omega)
      _ = _ := by ring
  rw [hn, show (8*n+1-1)/4 = 2*n by omega, pow_add, pow_mul,
    pow_mul, pow_add, pow_mul]
  norm_num

/-- The higher digit convolution in Lemma 5. -/
lemma digit_cancel (B : ℕ → ℚ) (H : ℕ) (h : Odd H) :
    ∑ q ∈ Finset.range (H + 1), (-1 : ℚ)^q * B q * B (H-q) = 0 := by
  let f (q : ℕ) := (-1 : ℚ)^q * B q * B (H-q)
  have he : (∑ q ∈ Finset.range (H+1), f q) =
      ∑ q ∈ Finset.range (H+1), -f q := by
    apply Finset.sum_bij' (fun q _ => H-q) (fun q _ => H-q)
    · intros; simp
    · intros; simp
    · intro q hq; simp at hq; omega
    · intro q hq; simp at hq; omega
    · intro q hq
      simp at hq
      have hs : (-1 : ℚ)^(H-q) = -(-1 : ℚ)^q := by
        calc
          _ = (-1 : ℚ)^(H-q+2*q) := by rw [pow_add, pow_mul]; norm_num
          _ = _ := by rw [show H-q+2*q = H+q by omega, pow_add, h.neg_one_pow]; ring
      unfold f
      rw [hs, show H-(H-q) = q by omega]
      ring
  rw [Finset.sum_neg_distrib] at he
  change ∑ q ∈ Finset.range (H+1), f q = 0
  linarith

/-- Lemma 1 reduced to its pointwise recurrence and boundary conditions. -/
lemma terminating_sum (T R : ℕ → ℕ → ℚ)
    (base : T 0 0 = 1) (cut : ∀ j, T j (j+1) = 0)
    (left : ∀ j, R j 0 = 0) (right : ∀ j, R j (j+2) = 0)
    (step : ∀ j k, k ≤ j+1 →
      T (j+1) k + ((4*(j:ℚ)+5)/(4*j+1)) * T j k = R j (k+1) - R j k)
    (j : ℕ) :
    ∑ k ∈ Finset.range (j+1), T j k = (-1:ℚ)^j * (4*j+1) := by
  induction j with
  | zero => simp [base]
  | succ j ih =>
    have h : (∑ k ∈ Finset.range (j+2), T (j+1) k) +
        ((4*(j:ℚ)+5)/(4*j+1)) * (∑ k ∈ Finset.range (j+2), T j k) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl (fun k hk =>
        step j k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))) ?_
      rw [Finset.sum_range_sub, right, left, sub_self]
    have ht : (∑ k ∈ Finset.range (j+2), T j k) = (-1:ℚ)^j * (4*j+1) := by
      rw [Finset.sum_range_succ, cut, add_zero, ih]
    rw [ht, ← mul_assoc, mul_right_comm ((4*(j:ℚ)+5)/(4*j+1)), div_mul_cancel₀ _ (by positivity)] at h
    rw [pow_succ, Nat.cast_succ]
    linarith

noncomputable def A (x : ℚ) (k : ℕ) := (ascPochhammer ℚ k).eval x

lemma A_next (x : ℚ) (k : ℕ) : A x (k+1) = (x+k)*A x k := by
  simp [A, ascPochhammer_succ_eval, mul_comm]

lemma shift (x : ℚ) (k : ℕ) : x*A (x+1) k = (x+k)*A x k := by
  induction k with
  | zero => simp [A]
  | succ k ih =>
    rw [A_next, A_next, mul_left_comm, ih, Nat.cast_succ]
    ring

lemma quarter_ne (j k : ℕ) : (j:ℚ)+1/4-k ≠ 0 := by
  rcases le_or_gt k j with h | h
  · have : (k:ℚ) ≤ j := by exact_mod_cast h
    linarith
  · have : (j:ℚ)+1 ≤ k := by exact_mod_cast h
    linarith

lemma A_pos (x : ℚ) (hx : 0 < x) (k : ℕ) : 0 < A x k := by
  induction k with
  | zero => simp [A]
  | succ k ih => rw [A_next]; positivity

lemma A_ne (j k : ℕ) : A (-((j:ℚ)+1/4)) k ≠ 0 := by
  induction k with
  | zero => simp [A]
  | succ k ih =>
    rw [A_next]
    exact mul_ne_zero (by intro h; apply quarter_ne j k; linarith) ih

noncomputable def T (j k : ℕ) : ℚ :=
  (-1:ℚ)^k * (8*k+1) * A (1/4) k / k.factorial *
  (A (-j) k / A (1-((j:ℚ)+1/4)) k) *
  (A ((j:ℚ)+1/2) k / A (1+((j:ℚ)+1/4)) k)

lemma T_cut (j : ℕ) : T j (j+1) = 0 := by
  simp [T, A_next]


lemma shift_div (x : ℚ) (k : ℕ) (hx : x ≠ 0) :
    A (x+1) k = (x+k)/x * A x k := by
  rw [div_mul_eq_mul_div, eq_div_iff hx, mul_comm, shift]

lemma row (j k : ℕ) :
    ((4*(j:ℚ)+5)/(4*j+1)) * T j k =
    ((j+1-k)*(j+1/2)*(j+5/4+k) /
      ((j+1)*(j+1/2+k)*(j+1/4-k))) * T (j+1) k := by
  have hn := quarter_ne j k
  unfold T
  rw [Nat.cast_succ,
    show -(j:ℚ) = -(j+1)+1 by ring,
    show 1-((j:ℚ)+1/4) = -(j+1/4)+1 by ring,
    show 1-((j:ℚ)+1+1/4) = -(j+1/4) by ring,
    show (j:ℚ)+1+1/2 = j+1/2+1 by ring,
    show 1+((j:ℚ)+1+1/4) = 1+(j+1/4)+1 by ring,
    shift_div (-((j:ℚ)+1)) k (neg_ne_zero.mpr (by positivity)),
    shift_div (-((j:ℚ)+1/4)) k (neg_ne_zero.mpr (by positivity)),
    shift_div ((j:ℚ)+1/2) k (by positivity),
    shift_div (1+((j:ℚ)+1/4)) k (by positivity)]
  have h : -((j:ℚ)+1/4)+k ≠ 0 := by intro e; apply hn; linarith
  have ha := A_ne j k
  have hb := A_pos (1+((j:ℚ)+1/4)) (by positivity) k
  have hc := Nat.factorial_pos k
  rw [show -((j:ℚ)+1/4)+k = -(j+1/4-k) by ring]
  field_simp (disch := first | assumption | positivity | (intro he; apply hn; linarith))
  <;> ring


noncomputable def R (j k : ℕ) : ℚ :=
  - (2*((j:ℚ)+5/4)-1) * k * (j+5/4+k) /
    ((j+1)*(1/4+2*k)*(j+1/2+k)) * T (j+1) k

lemma column (j k : ℕ) :
    R j (k+1) = (2*((j:ℚ)+5/4)-1)*(j+1-k)*(1/4+k) /
      ((j+1)*(1/4+2*k)*(j+1/4-k)) * T (j+1) k := by
  have hn := quarter_ne j k
  have ha := A_ne j k
  have hb := A_pos (1+((j:ℚ)+1+1/4)) (by positivity) k
  have hc := Nat.factorial_pos k
  unfold R T
  simp only [A_next, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  rw [show 1-((j:ℚ)+1+1/4) = -(j+1/4) by ring,
    show -((j:ℚ)+1/4)+k = -(j+1/4-k) by ring]
  field_simp (disch := first | assumption | positivity | (intro he; apply hn; linarith))
  <;> ring

lemma evaluation (j : ℕ) :
    ∑ k ∈ Finset.range (j+1), T j k = (-1:ℚ)^j * (4*j+1) := by
  apply terminating_sum T R _ T_cut _ _ _ j
  · simp [T, A]
  · intro i; simp [R]
  · intro i; unfold R; rw [T_cut (i+1), mul_zero]
  · intro i k _
    rw [row, column, R, ← sub_mul, ← one_add_mul]
    congr 1
    have hn := quarter_ne i k
    rw [one_add_div (mul_ne_zero (by positivity) hn),
      div_sub_div _ _ (by exact mul_ne_zero (by positivity) hn) (by positivity)]
    apply (div_eq_div_iff (mul_ne_zero (by positivity) hn)
      (mul_ne_zero (mul_ne_zero (by positivity) hn) (by positivity))).mpr
    ring


open Polynomial

noncomputable def paired : ℕ → ℚ[X]
  | 0 => 1
  | k+1 => (C ((1/4+(k:ℚ))^2) - X) * paired k

noncomputable def coeffQ (k : ℕ) : ℚ :=
  (-1:ℚ)^k * (8*k+1) * A (1/4) k / (k.factorial:ℚ)^3

noncomputable def cleared : ℕ → ℚ[X]
  | 0 => 1
  | k+1 => cleared k * (1 - C (1/((k:ℚ)+1)^2) * X) +
    C (coeffQ (k+1)) * paired (k+1)

lemma paired_eval (x : ℚ) (k : ℕ) :
    (paired k).eval (x^2) = A (1/4-x) k * A (1/4+x) k := by
  induction k with
  | zero => simp [paired, A]
  | succ k ih =>
    rw [paired, eval_mul, eval_sub, eval_C, eval_X, ih, A_next, A_next]
    ring

lemma paired_bound (k : ℕ) : (paired k).natDegree ≤ k := by
  induction k with
  | zero => simp [paired]
  | succ k ih =>
    rw [paired, mul_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add ih
      ((natDegree_sub_le _ _).trans (by simp)))

lemma cleared_bound (k : ℕ) : (cleared k).natDegree ≤ k := by
  induction k with
  | zero => simp [cleared]
  | succ k ih =>
    rw [cleared]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      apply Nat.add_le_add ih
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    · exact natDegree_mul_le.trans (by simpa using paired_bound (k+1))

lemma cleared_zero (m : ℕ) : (cleared m).eval 0 = S m := by
  induction m with
  | zero => simp [cleared, S]
  | succ m ih =>
    have h := paired_eval 0 (m+1)
    norm_num at h
    rw [cleared, eval_add, eval_mul, eval_mul, ih, h]
    unfold S
    rw [Finset.sum_range_succ _ (m+1)]
    simp only [eval_C, eval_sub, eval_one, eval_mul, eval_X, coeffQ, A]
    ring

noncomputable def node (j : ℕ) : ℚ := ((j:ℚ)+1/4)^2

noncomputable def normalizer (j m : ℕ) : ℚ :=
  A (1-((j:ℚ)+1/4)) m * A (1+((j:ℚ)+1/4)) m / (m.factorial:ℚ)^2

lemma normalizer_next (j m : ℕ) :
    normalizer j (m+1) = normalizer j m * (1 - 1/((m:ℚ)+1)^2 * node j) := by
  unfold normalizer node
  rw [A_next, A_next, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hm := Nat.factorial_pos m
  field_simp
  ring

lemma node_term (j k : ℕ) :
    coeffQ k * (paired k).eval (node j) = T j k * normalizer j k := by
  unfold node
  rw [paired_eval, show (1:ℚ)/4-(j+1/4) = -j by ring,
    show (1:ℚ)/4+(j+1/4) = j+1/2 by ring]
  have ha : A (1-((j:ℚ)+1/4)) k ≠ 0 := by
    induction k with
    | zero => simp [A]
    | succ k ih =>
      rw [A_next]
      apply mul_ne_zero _ ih
      intro h
      apply quarter_ne j (k+1)
      rw [Nat.cast_succ]
      linarith
  have hb := A_pos (1+((j:ℚ)+1/4)) (by positivity) k
  have hc := Nat.factorial_pos k
  unfold coeffQ T normalizer
  have cancel (a b c d e f : ℚ) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
      a / f^3 * (b*c) = a / f * (b/d) * (c/e) * (d*e/f^2) := by
    field_simp
  exact cancel _ _ _ _ _ _ ha hb.ne' (by positivity)

lemma cleared_eval (j m : ℕ) :
    (cleared m).eval (node j) =
      (∑ k ∈ Finset.range (m+1), T j k) * normalizer j m := by
  induction m with
  | zero => simp [cleared, T, normalizer, A]
  | succ m ih =>
    rw [cleared, eval_add, eval_mul, eval_mul, eval_C, ih, node_term,
      Finset.sum_range_succ _ (m+1), normalizer_next]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    ring

lemma T_tail (j k : ℕ) (h : j < k) : T j k = 0 := by
  have hz : A (-(j:ℚ)) k = 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [A_next]
      rcases eq_or_ne j k with rfl | hn
      · simp
      · rw [ih (by omega), mul_zero]
  simp [T, hz]

lemma node_value (j m : ℕ) (h : j ≤ m) :
    (cleared m).eval (node j) = (-1:ℚ)^j * (4*j+1) * normalizer j m := by
  rw [cleared_eval, ← evaluation]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro k _ hk
  simp only [Finset.mem_range] at hk
  exact T_tail j k (by omega)

lemma node_injective : Function.Injective node := by
  intro i j hij
  unfold node at hij
  have h : (i:ℚ) = j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with e | e
    · linarith
    · linarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) j]
  exact_mod_cast h

noncomputable def weight (m j : ℕ) : ℚ :=
  (-1:ℚ)^j * (4*j+1) * normalizer j m /
    ∏ i ∈ (Finset.range (m+1)).erase j, (1 - node j / node i)

lemma decomposition (m : ℕ) :
    S m = ∑ j ∈ Finset.range (m+1), weight m j := by
  have hd : (cleared m).degree < ↑(Finset.range (m+1)).card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (cleared_bound m))
  have he := Lagrange.eq_interpolate_of_eval_eq
    (r := fun j => (-1:ℚ)^j * (4*j+1) * normalizer j m)
    node_injective.injOn hd (fun j hj => node_value j m (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rw [← cleared_zero, he, Lagrange.interpolate_eq_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  have hf : ∀ i, 1 - node j / node i = (node j - node i) / (-node i) := by
    intro i
    have hi : node i ≠ 0 := by unfold node; positivity
    field_simp
    <;> ring
  simp only [weight, hf, Finset.prod_div_distrib]
  rw [div_div_eq_mul_div]
  ring

lemma normalizer_prod (j m : ℕ) :
    normalizer j m = ∏ i ∈ Finset.range m, (1 - node j / ((i:ℚ)+1)^2) := by
  induction m with
  | zero => simp [normalizer, A]
  | succ m ih =>
    rw [normalizer_next, ih, Finset.prod_range_succ, div_mul_eq_mul_div, one_mul]


lemma node_ne (i : ℕ) : node i ≠ 0 := by unfold node; positivity

/-- Each numerator factor, cleared to a ratio of integers and factored. -/
lemma factor_num (j i : ℕ) :
    1 - node j / ((i:ℚ)+1)^2 =
      (4*(i:ℚ)-4*j+3) * (4*(i:ℚ)+4*j+5) / (4*(i:ℚ)+4)^2 := by
  unfold node
  have h : (4*(i:ℚ)+4)^2 ≠ 0 := by positivity
  field_simp
  ring

/-- Each denominator factor, cleared to a ratio of integers and factored. -/
lemma factor_den (j i : ℕ) :
    1 - node j / node i =
      (4*(i:ℚ)-4*j) * (4*(i:ℚ)+4*j+2) / (4*(i:ℚ)+1)^2 := by
  unfold node
  have h : (4*(i:ℚ)+1)^2 ≠ 0 := by positivity
  field_simp
  ring

lemma num_factor_ne (j i : ℕ) : 1 - node j / ((i:ℚ)+1)^2 ≠ 0 := by
  rw [factor_num]
  refine div_ne_zero (mul_ne_zero (fun h => ?_) (by positivity)) (by positivity)
  have hc : ((4*i+3 : ℕ):ℚ) = ((4*j : ℕ):ℚ) := by push_cast; linarith
  have := Nat.cast_injective (R := ℚ) hc
  omega

lemma den_factor_ne (j i : ℕ) (hne : i ≠ j) : 1 - node j / node i ≠ 0 := by
  rw [factor_den]
  refine div_ne_zero (mul_ne_zero (fun h => ?_) (by positivity)) (by positivity)
  have hc : ((i:ℚ)) = ((j:ℚ)) := by linarith
  exact hne (Nat.cast_injective (R := ℚ) hc)

/-- The interpolation weight written out as an explicit ratio of products. -/
lemma weight_prod (m j : ℕ) :
    weight m j = (-1:ℚ)^j * (4*j+1) *
      (∏ i ∈ Finset.range m, (1 - node j / ((i:ℚ)+1)^2)) /
      ∏ i ∈ (Finset.range (m+1)).erase j, (1 - node j / node i) := by
  rw [weight, normalizer_prod]

def liftIndex (p j : ℕ) := (p^2-1)/4 + p^2*j

lemma square_mod_four (p : ℕ) (hp : p % 4 = 3) : p^2 % 4 = 1 := by
  rw [pow_two, Nat.mul_mod, hp]

lemma lift_eq (p j : ℕ) (hp : p % 4 = 3) :
    4 * liftIndex p j + 1 = p^2 * (4*j+1) := by
  have h := square_mod_four p hp
  unfold liftIndex
  rw [mul_add, mul_add (p^2), mul_one, mul_left_comm 4 (p^2)]
  omega

lemma lift_node (p j : ℕ) (hp : p % 4 = 3) :
    node (liftIndex p j) = (p:ℚ)^4 * node j := by
  have h : 4 * (liftIndex p j : ℚ) + 1 = (p:ℚ)^2 * (4*j+1) := by
    exact_mod_cast lift_eq p j hp
  unfold node
  rw [show (liftIndex p j : ℚ)+1/4 = (p:ℚ)^2 * (j+1/4) by linarith]
  ring

lemma lift_iff (p i : ℕ) (hp : p % 4 = 3) :
    p^2 ∣ 4*i+1 ↔ ∃ j, liftIndex p j = i := by
  constructor
  · rintro ⟨q, hq⟩
    have h : q % 4 = 1 := by
      have he := congrArg (fun n : ℕ => n % 4) hq
      change (4*i+1) % 4 = (p^2*q) % 4 at he
      rw [Nat.mul_mod (p^2), square_mod_four p hp, one_mul, Nat.mod_mod] at he
      omega
    refine ⟨q/4, ?_⟩
    have he := lift_eq p (q/4) hp
    rw [show 4*(q/4)+1 = q by omega, ← hq] at he
    omega
  · rintro ⟨j, rfl⟩
    exact ⟨4*j+1, lift_eq p j hp⟩

lemma lift_bound (p r j : ℕ) (hp : p % 4 = 3) (hr : 2 ≤ r) :
    liftIndex p j ≤ p^r / 4 ↔ j ≤ p^(r-2) / 4 := by
  have h : 0 < p^2 := pow_pos (by omega) _
  have he : p^r = p^2 * p^(r-2) := by rw [← pow_add, Nat.add_sub_of_le hr]
  have hlt : 4 * liftIndex p j + 1 ≤ p^r ↔ 4*j+1 ≤ p^(r-2) := by
    rw [lift_eq p j hp, he, Nat.mul_le_mul_left_iff h]
  have hn (n : ℕ) : p^n % 2 = 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih, show p % 2 = 1 by omega]
  have h₁ := hn r
  have h₂ := hn (r-2)
  omega

lemma sum_lift (p r : ℕ) (hp : p % 4 = 3) (hr : 2 ≤ r) (f : ℕ → ℚ) :
    (∑ i ∈ (Finset.range (p^r / 4 + 1)).filter (fun i => p^2 ∣ 4*i+1), f i) =
    ∑ j ∈ Finset.range (p^(r-2) / 4 + 1), f (liftIndex p j) := by
  symm
  apply Finset.sum_bij (fun j _ => liftIndex p j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, lift_bound p r j hp hr,
      lift_iff p _ hp] at *
    exact ⟨hj, j, rfl⟩
  · intro i _ j _ hij
    have h : 0 < p^2 := pow_pos (by omega) _
    unfold liftIndex at hij
    exact Nat.eq_of_mul_eq_mul_left h (Nat.add_left_cancel hij)
  · intro i hi
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
    obtain ⟨j, rfl⟩ := (lift_iff p i hp).mp hd
    exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le ((lift_bound p r j hp hr).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))), rfl⟩
  · intros
    rfl

lemma numerator_lift (p r j : ℕ) (hp : p % 4 = 3) (hr : 2 ≤ r) :
    (∏ i ∈ (Finset.range (p^r / 4)).filter (fun i => p^2 ∣ i+1),
      (1 - node (liftIndex p j) / ((i:ℚ)+1)^2)) = normalizer j (p^(r-2)/4) := by
  have hp0 : 0 < p := by omega
  have h : 0 < p^2 := pow_pos (by omega) _
  have he : p^r = p^2 * p^(r-2) := by rw [← pow_add, Nat.add_sub_of_le hr]
  have bound (i : ℕ) : p^2*(i+1) ≤ p^r/4 ↔ i < p^(r-2)/4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), mul_assoc, he,
      Nat.mul_le_mul_left_iff h, ← Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    rfl
  rw [normalizer_prod]
  symm
  apply Finset.prod_bij (fun i _ => p^2*(i+1)-1)
  · intro i hi
    have hi' := (bound i).mpr (Finset.mem_range.mp hi)
    have ht := Nat.mul_pos h (Nat.succ_pos i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.sub_lt ht Nat.one_pos).trans_le hi'), i+1, Nat.sub_add_cancel ht⟩
  · intro i _ k _ hik
    have hi := Nat.mul_pos h (Nat.succ_pos i)
    have hk := Nat.mul_pos h (Nat.succ_pos k)
    have eq := congrArg (fun n : ℕ => n+1) hik
    rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hk] at eq
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left h eq)
  · intro i hi
    obtain ⟨hi, q, hq⟩ := Finset.mem_filter.mp hi
    have hq' : q ≠ 0 := by rintro rfl; simp at hq
    have ht : p^2*(q-1+1) = i+1 := by rw [Nat.sub_add_cancel (by omega), ← hq]
    exact ⟨q-1, Finset.mem_range.mpr ((bound _).mp (ht.le.trans (Finset.mem_range.mp hi))), by omega⟩
  · intro i _
    have ht := Nat.mul_pos h (Nat.succ_pos i)
    have hc : ((p^2*(i+1)-1:ℕ):ℚ)+1 = (p:ℚ)^2*(i+1) := by
      exact_mod_cast Nat.sub_add_cancel ht
    rw [hc, lift_node p j hp, mul_pow, ← pow_mul, mul_div_mul_left _ _
      (by positivity : (p:ℚ)^4 ≠ 0)]

lemma denominator_lift (p r j : ℕ) (hp : p % 4 = 3) (hr : 2 ≤ r) :
    (∏ i ∈ ((Finset.range (p^r/4+1)).erase (liftIndex p j)).filter
      (fun i => p^2 ∣ 4*i+1), (1 - node (liftIndex p j) / node i)) =
    ∏ i ∈ (Finset.range (p^(r-2)/4+1)).erase j, (1 - node j / node i) := by
  have hinj : Function.Injective (liftIndex p) := by
    intro a b hab
    unfold liftIndex at hab
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) 2) (Nat.add_left_cancel hab)
  symm
  apply Finset.prod_bij (fun i _ => liftIndex p i)
  · intro i hi
    obtain ⟨hn, hi⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hinj.ne hn,
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((lift_bound p r i hp hr).mpr
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))⟩, 4*i+1, lift_eq p i hp⟩
  · exact fun _ _ _ _ h => hinj h
  · intro i hi
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
    obtain ⟨k, rfl⟩ := (lift_iff p i hp).mp hd
    obtain ⟨hn, hi⟩ := Finset.mem_erase.mp hi
    exact ⟨k, Finset.mem_erase.mpr ⟨fun e => hn (congrArg _ e),
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((lift_bound p r k hp hr).mp
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))⟩, rfl⟩
  · intro i _
    have h : 0 < p := by omega
    rw [lift_node p j hp, lift_node p i hp, mul_div_mul_left _ _ (by positivity)]


noncomputable def residual (p m x : ℕ) : ℚ :=
  (∏ i ∈ (Finset.range m).filter (fun i => ¬ p^2 ∣ i+1),
    (1 - node x / ((i:ℚ)+1)^2)) /
  ∏ i ∈ (Finset.range (m+1)).filter (fun i => ¬ p^2 ∣ 4*i+1),
    (1 - node x / node i)

lemma weight_descent (p r j : ℕ) (hp : p % 4 = 3) (hr : 2 ≤ r) :
    weight (p^r/4) (liftIndex p j) = (p:ℚ)^2 * weight (p^(r-2)/4) j *
      residual p (p^r/4) (liftIndex p j) := by
  have hc : 4 * (liftIndex p j : ℚ) + 1 = (p:ℚ)^2 * (4*j+1) := by
    exact_mod_cast lift_eq p j hp
  have hs : (-1:ℚ)^(liftIndex p j) = (-1:ℚ)^j := descent_sign p j hp
  have he : ((Finset.range (p^r/4+1)).erase (liftIndex p j)).filter
      (fun i => ¬ p^2 ∣ 4*i+1) =
      (Finset.range (p^r/4+1)).filter (fun i => ¬ p^2 ∣ 4*i+1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by
      rintro rfl
      exact h.2 ⟨4*j+1, lift_eq p j hp⟩, h.1⟩, h.2⟩⟩
  unfold weight residual
  rw [hs, hc, normalizer_prod, ← Finset.prod_filter_mul_prod_filter_not
    (Finset.range (p^r/4)) (fun i => p^2 ∣ i+1), numerator_lift p r j hp hr,
    ← Finset.prod_filter_mul_prod_filter_not
      ((Finset.range (p^r/4+1)).erase (liftIndex p j)) (fun i => p^2 ∣ 4*i+1),
    denominator_lift p r j hp hr, he]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring


lemma D_split (p r : ℕ) (hp : p % 4 = 3) (hr : 2 ≤ r) :
    D p r =
      (∑ i ∈ (Finset.range (p^r/4+1)).filter (fun i => ¬ p^2 ∣ 4*i+1),
        weight (p^r/4) i) +
      ∑ j ∈ Finset.range (p^(r-2)/4+1), (p:ℚ)^2 * weight (p^(r-2)/4) j *
        (residual p (p^r/4) (liftIndex p j) - 1) := by
  unfold D
  rw [decomposition, decomposition, ← Finset.sum_filter_add_sum_filter_not
    (Finset.range (p^r/4+1)) (fun i => p^2 ∣ 4*i+1), sum_lift p r hp hr,
    add_comm, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [weight_descent p r j hp hr, mul_sub, mul_one]


/-- Adding a term of strictly larger valuation leaves the valuation fixed. -/
lemma val_shift {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : padicValRat p a < padicValRat p b) :
    padicValRat p (a + b) = padicValRat p a := by
  have hab : a + b ≠ 0 := by
    intro h
    have hba : b = -a := by linarith [h]
    rw [hba, padicValRat.neg] at hlt
    exact absurd rfl hlt.ne
  rw [padicValRat.add_eq_min hab ha hb hlt.ne, min_eq_left hlt.le]

def Deep (p : ℕ) (k : ℤ) (a : ℚ) : Prop := a = 0 ∨ k ≤ padicValRat p a

section
variable {p : ℕ} [Fact p.Prime] {k : ℤ} {a b : ℚ}

lemma Deep.add (ha : Deep p k a) (hb : Deep p k b) : Deep p k (a+b) := by
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · exact Or.inr (by simpa using ha)
  by_cases h : a+b = 0
  · exact Or.inl h
  exact Or.inr ((le_min ha hb).trans (padicValRat.min_le_padicValRat_add h))

lemma Deep.zero : Deep p k (0:ℚ) := Or.inl rfl

lemma Deep.mono {k' : ℤ} (hk : k' ≤ k) (ha : Deep p k a) : Deep p k' a :=
  ha.imp id hk.trans

lemma Deep.sum (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, Deep p k (f i)) :
    Deep p k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Deep]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma Deep.neg (ha : Deep p k a) : Deep p k (-a) := by
  simpa [Deep, padicValRat.neg] using ha

lemma Deep.unit (hk : 0 < k) (ha : Deep p k (a-1)) :
    a ≠ 0 ∧ padicValRat p a = 0 := by
  rcases ha with h | h
  · rw [sub_eq_zero.mp h]
    simp
  have ht := hk.trans_le h
  have hn : a ≠ 0 := by
    intro he
    simp [he, padicValRat.neg] at ht
  refine ⟨hn, ?_⟩
  have hl := padicValRat.min_le_padicValRat_add (p := p)
    (show 1 + (a-1) ≠ 0 by simpa using hn)
  have hu := padicValRat.min_le_padicValRat_add (p := p)
    (show a + -(a-1) ≠ 0 by ring_nf; norm_num)
  rw [show a + -(a-1) = 1 by ring, padicValRat.neg, padicValRat.one] at hu
  rw [show 1 + (a-1) = a by ring, padicValRat.one] at hl
  omega

lemma Deep.prod (hk : 0 < k) (s : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ i ∈ s, Deep p k (f i - 1)) : Deep p k ((∏ i ∈ s, f i) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp [Deep]
  | @insert i s hi ih =>
    have h := hf i (by simp)
    obtain ⟨hn, hv⟩ := h.unit hk
    have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, show f i * (∏ j ∈ s, f j) - 1 =
      f i * ((∏ j ∈ s, f j) - 1) + (f i - 1) by ring]
    refine Deep.add ?_ h
    by_cases hz : (∏ j ∈ s, f j) - 1 = 0
    · exact Or.inl (by rw [hz, mul_zero])
    exact Or.inr (by rw [padicValRat.mul hn hz, hv, zero_add]; exact hs.resolve_left hz)

lemma Deep.quot (hk : 0 < k) (ha : Deep p k (a-1)) (hb : Deep p k (b-1)) :
    Deep p k (a/b-1) := by
  obtain ⟨hn, hv⟩ := hb.unit hk
  have h := ha.add hb.neg
  rw [show a-1 + -(b-1) = a-b by ring] at h
  rw [div_sub_one hn]
  by_cases hz : a-b = 0
  · exact Or.inl (by rw [hz, zero_div])
  exact Or.inr (by rw [padicValRat.div hz hn, hv, sub_zero]; exact h.resolve_left hz)

end

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma node_val (hm : p % 4 = 3) (i : ℕ) :
    padicValRat p (node i) = 2 * (multiplicity p (4*i+1) : ℤ) := by
  have h2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have h4 : ¬ p ∣ 4 := fun h => (hp.out.dvd_mul.mp (show p ∣ 2*2 from h)).elim h2 h2
  rw [node, show (i:ℚ)+1/4 = ((4*i+1 : ℕ):ℚ) / ((4:ℕ):ℚ) by push_cast; ring,
    padicValRat.pow, padicValRat.div (by positivity) (by norm_num),
    padicValRat.of_nat, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd h4]
  norm_num

lemma not_dvd_two (hm : p % 4 = 3) : ¬ p ∣ 2 := fun h => by
  have := Nat.le_of_dvd (by decide : 0 < 2) h
  omega

lemma not_dvd_four (hm : p % 4 = 3) : ¬ p ∣ 4 := fun h =>
  (hp.out.dvd_mul.mp (show p ∣ 2*2 from h)).elim (not_dvd_two hm) (not_dvd_two hm)

lemma val_two (hm : p % 4 = 3) : padicValRat p 2 = 0 := by
  rw [show (2:ℚ) = ((2:ℕ):ℚ) by norm_num, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (not_dvd_two hm)]
  rfl

lemma val_four (hm : p % 4 = 3) : padicValRat p 4 = 0 := by
  rw [show (4:ℚ) = ((4:ℕ):ℚ) by norm_num, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (not_dvd_four hm)]
  rfl

/-- Valuation of one denominator factor, split into its integer pieces. -/
lemma val_den_factor (hm : p % 4 = 3) (j i : ℕ) (hne : i ≠ j) :
    padicValRat p (1 - node j / node i) =
      padicValInt p ((i:ℤ) - j) + (multiplicity p (2*i+2*j+1) : ℤ)
        - 2 * (multiplicity p (4*i+1) : ℤ) := by
  have hz : ((i:ℤ) - j) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hz' : (((i:ℤ) - j : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have e1 : 4*(i:ℚ)-4*j = (4:ℚ) * (((i:ℤ) - j : ℤ) : ℚ) := by push_cast; ring
  have e2 : 4*(i:ℚ)+4*j+2 = (2:ℚ) * (((2*i+2*j+1 : ℕ)) : ℚ) := by push_cast; ring
  have e3 : 4*(i:ℚ)+1 = ((4*i+1 : ℕ) : ℚ) := by push_cast; ring
  have h2 : (((2*i+2*j+1 : ℕ)) : ℚ) ≠ 0 := by positivity
  have h3 : (((4*i+1 : ℕ)) : ℚ) ≠ 0 := by positivity
  have hA : (4:ℚ) * (((i:ℤ) - j : ℤ) : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hz'
  have hB : (2:ℚ) * (((2*i+2*j+1 : ℕ)) : ℚ) ≠ 0 := mul_ne_zero (by norm_num) h2
  rw [factor_den, e1, e2, e3,
    padicValRat.div (mul_ne_zero hA hB) (pow_ne_zero 2 h3),
    padicValRat.mul hA hB,
    padicValRat.mul (by norm_num) hz', padicValRat.mul (by norm_num) h2,
    padicValRat.pow, val_two hm, val_four hm,
    padicValRat.of_int, padicValRat.of_nat, padicValRat.of_nat]
  ring

/-- Valuation of one numerator factor, split into its integer pieces. -/
lemma val_num_factor (hm : p % 4 = 3) (j i : ℕ) :
    padicValRat p (1 - node j / ((i:ℚ)+1)^2) =
      padicValInt p (4*(i:ℤ)-4*j+3) + (multiplicity p (4*i+4*j+5) : ℤ)
        - 2 * (multiplicity p (i+1) : ℤ) := by
  have hz : (4*(i:ℤ)-4*j+3) ≠ 0 := by omega
  have hz' : ((4*(i:ℤ)-4*j+3 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have e1 : 4*(i:ℚ)-4*j+3 = ((4*(i:ℤ)-4*j+3 : ℤ) : ℚ) := by push_cast; ring
  have e2 : 4*(i:ℚ)+4*j+5 = (((4*i+4*j+5 : ℕ)) : ℚ) := by push_cast; ring
  have e3 : 4*(i:ℚ)+4 = (4:ℚ) * (((i+1 : ℕ)) : ℚ) := by push_cast; ring
  have h2 : (((4*i+4*j+5 : ℕ)) : ℚ) ≠ 0 := by positivity
  have h3 : (((i+1 : ℕ)) : ℚ) ≠ 0 := by positivity
  rw [factor_num, e1, e2, e3,
    padicValRat.div (mul_ne_zero hz' h2) (pow_ne_zero 2 (mul_ne_zero (by norm_num) h3)),
    padicValRat.mul hz' h2, padicValRat.pow, padicValRat.mul (by norm_num) h3,
    val_four hm, padicValRat.of_int, padicValRat.of_nat, padicValRat.of_nat]
  ring

/-- An integer below `p^r` in absolute value has valuation below `r`. -/
lemma val_lt_of_abs_lt {r : ℕ} {a : ℤ} (h0 : a ≠ 0) (hlt : a.natAbs < p^r) :
    (padicValInt p a : ℤ) < r := by
  by_contra! he
  have hn : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
  have : p^r ∣ a.natAbs := by
    rw [Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one hn]
    exact_mod_cast he
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) this) (by omega)

lemma val_pow_self (r : ℕ) : padicValRat p ((p:ℚ)^r) = r := by
  rw [padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]

/-- Reflection across `p^r` preserves the valuation of an integer of smaller valuation. -/
lemma val_pow_sub {r : ℕ} {a : ℤ} (h0 : a ≠ 0) (hv : (padicValInt p a : ℤ) < r) :
    padicValRat p ((((p:ℤ)^r - a : ℤ) : ℚ)) = padicValRat p ((a : ℤ) : ℚ) := by
  have hpr : ((p:ℚ))^r ≠ 0 := by
    have := hp.out.pos
    positivity
  have hane : ((a : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h0
  have hv : padicValRat p (-((a : ℤ) : ℚ)) < padicValRat p ((p:ℚ)^r) := by
    rw [padicValRat.neg, val_pow_self, padicValRat.of_int]
    exact hv
  have hsum : ((((p:ℤ)^r - a : ℤ) : ℚ)) = -((a : ℤ) : ℚ) + (p:ℚ)^r := by
    push_cast; ring
  rw [hsum, val_shift (neg_ne_zero.mpr hane) hpr hv, padicValRat.neg]

/-- Translation by `p^r` preserves the valuation of a smaller integer. -/
lemma val_pow_add {r : ℕ} {a : ℤ} (h0 : a ≠ 0) (hv : (padicValInt p a : ℤ) < r) :
    padicValRat p (((a + (p:ℤ)^r : ℤ) : ℚ)) = padicValRat p ((a : ℤ) : ℚ) := by
  have hpr : ((p:ℚ))^r ≠ 0 := by
    have := hp.out.pos
    positivity
  have hane : ((a : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h0
  have hv : padicValRat p ((a : ℤ) : ℚ) < padicValRat p ((p:ℚ)^r) := by
    rw [val_pow_self, padicValRat.of_int]
    exact hv
  rw [show (((a + (p:ℤ)^r : ℤ) : ℚ)) = ((a : ℤ) : ℚ) + (p:ℚ)^r by push_cast; ring,
    val_shift hane hpr hv]

/-- Valuation is additive over a product of nonzero factors. -/
lemma val_prod (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      padicValRat.mul (hf i (by simp))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Two integers summing to `p^r`, the smaller one nonzero, have equal valuation. -/
lemma val_pair {r : ℕ} {a b : ℤ} (hab : a + b = (p:ℤ)^r)
    (ha : a ≠ 0) (hv : (padicValInt p a : ℤ) < r) :
    padicValRat p ((b:ℚ)) = padicValRat p ((a:ℚ)) := by
  rw [show b = (p:ℤ)^r - a by linarith]
  exact val_pow_sub ha hv

/-- Size version of `val_pair`, convenient when the factor is visibly small. -/
lemma val_pair_lt {r : ℕ} {a b : ℤ} (hab : a + b = (p:ℤ)^r)
    (ha : a ≠ 0) (hlt : a.natAbs < p^r) :
    padicValRat p ((b:ℚ)) = padicValRat p ((a:ℚ)) :=
  val_pair hab ha (val_lt_of_abs_lt ha hlt)

lemma val_mul_four (hm : p % 4 = 3) {n : ℕ} (hn : n ≠ 0) :
    (multiplicity p (4*n) : ℤ) = (multiplicity p n : ℤ) := by
  rw [Nat.multiplicity_mul (by norm_num) hn,
    multiplicity_eq_zero_of_not_dvd (not_dvd_four hm), Nat.cast_add]
  norm_num

lemma val_mul_two (hm : p % 4 = 3) {n : ℕ} (hn : n ≠ 0) :
    (multiplicity p (2*n) : ℤ) = (multiplicity p n : ℤ) := by
  rw [Nat.multiplicity_mul (by norm_num) hn,
    multiplicity_eq_zero_of_not_dvd (not_dvd_two hm), Nat.cast_add]
  norm_num

/-- Lemma 3's pairing: at an even level the numerator factor at `i+1` and the
denominator factor at the reflected node `i'` have the same valuation. -/
lemma pair_val (hm : p % 4 = 3) {r m i i' j : ℕ} (hN : 4*m+1 = p^r)
    (hsum : i' + i + 1 = m) (hj : j ≤ m) (hne : i' ≠ j) :
    padicValRat p (1 - node j / node i') =
      padicValRat p (1 - node j / ((i:ℚ)+1)^2) := by
  have hNZ : 4*(m:ℤ)+1 = (p:ℤ)^r := by exact_mod_cast hN
  have hsumZ : (i':ℤ) + i + 1 = m := by exact_mod_cast hsum
  have hjZ : (j:ℤ) ≤ m := by exact_mod_cast hj
  have hi0 : (0:ℤ) ≤ i := Int.natCast_nonneg i
  have hi'0 : (0:ℤ) ≤ i' := Int.natCast_nonneg i'
  have hj0 : (0:ℤ) ≤ j := Int.natCast_nonneg j
  have hcast : ((p^r : ℕ) : ℤ) = (p:ℤ)^r := by push_cast; ring
  -- the three index translations
  have e3 : (multiplicity p (4*i'+1) : ℤ) = (multiplicity p (i+1) : ℤ) := by
    have hab : ((4*(i+1) : ℕ) : ℤ) + ((4*i'+1 : ℕ) : ℤ) = (p:ℤ)^r := by
      push_cast; linarith
    have hlt : ((4*(i+1) : ℕ) : ℤ).natAbs < p^r := by
      rw [Int.natAbs_natCast]
      have : 4*(i+1) ≤ 4*m := by omega
      omega
    have h := val_pair_lt hab (by positivity) hlt
    rw [show ((((4*i'+1 : ℕ)) : ℤ) : ℚ) = ((4*i'+1 : ℕ) : ℚ) by push_cast; ring,
      show ((((4*(i+1) : ℕ)) : ℤ) : ℚ) = ((4*(i+1) : ℕ) : ℚ) by push_cast; ring,
      padicValRat.of_nat, padicValRat.of_nat] at h
    rw [h, val_mul_four hm (by omega)]
  have e1 : padicValInt p ((i':ℤ) - j) = (multiplicity p (4*i+4*j+5) : ℤ) := by
    have hz : 4*((i':ℤ) - j) ≠ 0 := by
      have : (i':ℤ) ≠ j := by exact_mod_cast hne
      omega
    have hab : 4*((i':ℤ) - j) + ((4*i+4*j+5 : ℕ) : ℤ) = (p:ℤ)^r := by
      push_cast; linarith
    have hlt : (4*((i':ℤ) - j)).natAbs < p^r := by
      have habs : ((4*((i':ℤ) - j)).natAbs : ℤ) = |4*((i':ℤ) - j)| :=
        (Int.abs_eq_natAbs _).symm
      have hb : |4*((i':ℤ) - j)| < ((p^r : ℕ) : ℤ) := by
        rw [hcast, abs_lt]
        constructor <;> linarith
      have : ((4*((i':ℤ) - j)).natAbs : ℤ) < ((p^r : ℕ) : ℤ) := by rw [habs]; exact hb
      exact_mod_cast this
    have h := val_pair_lt hab hz hlt
    rw [show ((((4*i+4*j+5 : ℕ)) : ℤ) : ℚ) = ((4*i+4*j+5 : ℕ) : ℚ) by push_cast; ring,
      padicValRat.of_nat,
      show ((4*((i':ℤ) - j) : ℤ) : ℚ) = (4:ℚ) * ((((i':ℤ) - j : ℤ)) : ℚ) by push_cast; ring,
      padicValRat.mul (by norm_num) (Int.cast_ne_zero.mpr (by omega)),
      val_four hm, zero_add, padicValRat.of_int] at h
    exact h.symm
  have e2 : (multiplicity p (2*i'+2*j+1) : ℤ) = padicValInt p (4*(i:ℤ)-4*j+3) := by
    have hz : 4*(i:ℤ)-4*j+3 ≠ 0 := by omega
    have hab : (4*(i:ℤ)-4*j+3) + ((4*i'+4*j+2 : ℕ) : ℤ) = (p:ℤ)^r := by
      push_cast; linarith
    have hlt : (4*(i:ℤ)-4*j+3).natAbs < p^r := by
      have habs : ((4*(i:ℤ)-4*j+3).natAbs : ℤ) = |4*(i:ℤ)-4*j+3| :=
        (Int.abs_eq_natAbs _).symm
      have hb : |4*(i:ℤ)-4*j+3| < ((p^r : ℕ) : ℤ) := by
        rw [hcast, abs_lt]
        constructor <;> linarith
      have : ((4*(i:ℤ)-4*j+3).natAbs : ℤ) < ((p^r : ℕ) : ℤ) := by rw [habs]; exact hb
      exact_mod_cast this
    have h := val_pair_lt hab hz hlt
    rw [show ((((4*i'+4*j+2 : ℕ)) : ℤ) : ℚ) = ((4*i'+4*j+2 : ℕ) : ℚ) by push_cast; ring,
      padicValRat.of_nat, padicValRat.of_int] at h
    rw [← h, show 4*i'+4*j+2 = 2*(2*i'+2*j+1) by ring, val_mul_two hm (by omega)]
  rw [val_den_factor hm j i' hne, val_num_factor hm j i, e1, e2, e3]
  ring

lemma pow_mod_four (hm : p % 4 = 3) {r : ℕ} (hr : Even r) : p^r % 4 = 1 := by
  obtain ⟨s, rfl⟩ := hr
  rw [show s+s = 2*s by ring, pow_mul, Nat.pow_mod, square_mod_four p hm, one_pow]
  norm_num

/-- At an even level the node set reaches exactly to `p^r/4`. -/
lemma even_level (hm : p % 4 = 3) {r : ℕ} (hr : Even r) : 4*(p^r/4)+1 = p^r := by
  have h := pow_mod_four hm hr
  omega

lemma pow_mod_four_odd (hm : p % 4 = 3) {r : ℕ} (hr : ¬ Even r) : p^r % 4 = 3 := by
  obtain ⟨s, rfl⟩ := Nat.not_even_iff_odd.mp hr
  rw [pow_succ, Nat.mul_mod, pow_mul, Nat.pow_mod, square_mod_four p hm, one_pow, hm]
  norm_num

/-- At an odd level the top node sits two quarters below `p^r/4`. -/
lemma odd_level (hm : p % 4 = 3) {r : ℕ} (hr : ¬ Even r) : 4*(p^r/4)+3 = p^r := by
  have h := pow_mod_four_odd hm hr
  omega

/-- Nodes short of the top have valuation below the level. -/
lemma node_val_lt {r m j : ℕ} (hN : 4*m+1 = p^r) (hj : j < m) :
    (multiplicity p (4*j+1) : ℤ) < r := by
  have h := val_lt_of_abs_lt (p := p) (r := r) (a := ((4*j+1 : ℕ) : ℤ))
    (by positivity) (by rw [Int.natAbs_natCast]; omega)
  rwa [padicValInt.of_nat] at h

/-- Lemma 3's unpaired denominator factor, at the top node. -/
lemma top_den_val (hm : p % 4 = 3) {r m j : ℕ} (hN : 4*m+1 = p^r) (hj : j < m) :
    padicValRat p (1 - node j / node m) =
      2 * (multiplicity p (4*j+1) : ℤ) - 2 * r := by
  have hNZ : 4*(m:ℤ)+1 = (p:ℤ)^r := by exact_mod_cast hN
  have hNQ : 4*(m:ℚ)+1 = (p:ℚ)^r := by exact_mod_cast hN
  have hjZ : (j:ℤ) < m := by exact_mod_cast hj
  have hne : m ≠ j := by omega
  have hv := node_val_lt hN hj
  have h1 : padicValInt p ((m:ℤ) - j) = (multiplicity p (4*j+1) : ℤ) := by
    have hab : ((4*j+1 : ℕ) : ℤ) + 4*((m:ℤ) - j) = (p:ℤ)^r := by push_cast; linarith
    have h := val_pair_lt hab (by positivity) (by rw [Int.natAbs_natCast]; omega)
    rw [show ((4*((m:ℤ) - j) : ℤ) : ℚ) = (4:ℚ) * ((((m:ℤ) - j : ℤ)) : ℚ) by push_cast; ring,
      padicValRat.mul (by norm_num) (Int.cast_ne_zero.mpr (by omega)),
      val_four hm, zero_add, padicValRat.of_int,
      show ((((4*j+1 : ℕ)) : ℤ) : ℚ) = ((4*j+1 : ℕ) : ℚ) by push_cast; ring,
      padicValRat.of_nat] at h
    exact h
  have h2 : (multiplicity p (2*m+2*j+1) : ℤ) = (multiplicity p (4*j+1) : ℤ) := by
    have hvi : (padicValInt p ((4*j+1 : ℕ) : ℤ) : ℤ) < r := by
      rwa [padicValInt.of_nat]
    have h := val_pow_add (p := p) (r := r) (a := ((4*j+1 : ℕ) : ℤ)) (by positivity) hvi
    rw [show (((((4*j+1 : ℕ) : ℤ) + (p:ℤ)^r : ℤ)) : ℚ) = ((2*(2*m+2*j+1) : ℕ) : ℚ) by
        push_cast; linarith,
      show ((((4*j+1 : ℕ)) : ℤ) : ℚ) = ((4*j+1 : ℕ) : ℚ) by push_cast; ring,
      padicValRat.of_nat, padicValRat.of_nat] at h
    rw [← val_mul_two hm (show 2*m+2*j+1 ≠ 0 by omega)]
    exact h
  have h3 : (multiplicity p (4*m+1) : ℤ) = r := by
    rw [hN, Nat.multiplicity_prime_pow]
  rw [val_den_factor hm j m hne, h1, h2, h3]
  ring

/-- Lemma 3's unpaired numerator factor, at index `i` with `i + j + 1 = m`. -/
lemma free_num_val (hm : p % 4 = 3) {r m i j : ℕ} (hN : 4*m+1 = p^r)
    (hij : i + j + 1 = m) :
    padicValRat p (1 - node j / ((i:ℚ)+1)^2) =
      (r:ℤ) - (multiplicity p (4*j+1) : ℤ) := by
  have hNZ : 4*(m:ℤ)+1 = (p:ℤ)^r := by exact_mod_cast hN
  have hijZ : (i:ℤ) + j + 1 = m := by exact_mod_cast hij
  have hj : j < m := by omega
  have hv := node_val_lt hN hj
  have n1 : (multiplicity p (4*i+4*j+5) : ℤ) = r := by
    rw [show 4*i+4*j+5 = 4*m+1 by omega, hN, Nat.multiplicity_prime_pow]
  have n2 : padicValInt p (4*(i:ℤ)-4*j+3) = (multiplicity p (4*j+1) : ℤ) := by
    have hmul : (multiplicity p (2*(4*j+1)) : ℤ) = (multiplicity p (4*j+1) : ℤ) :=
      val_mul_two hm (by omega)
    have hvi : (padicValInt p ((2*(4*j+1) : ℕ) : ℤ) : ℤ) < r := by
      rw [padicValInt.of_nat]
      omega
    have hab : ((2*(4*j+1) : ℕ) : ℤ) + (4*(i:ℤ)-4*j+3) = (p:ℤ)^r := by
      push_cast; linarith
    have h := val_pair hab (by positivity) hvi
    rw [show ((((2*(4*j+1) : ℕ)) : ℤ) : ℚ) = ((2*(4*j+1) : ℕ) : ℚ) by push_cast; ring,
      padicValRat.of_nat, padicValRat.of_int] at h
    rw [h, hmul]
  have n3 : (multiplicity p (i+1) : ℤ) = (multiplicity p (4*j+1) : ℤ) := by
    have hab : ((4*j+1 : ℕ) : ℤ) + ((4*(i+1) : ℕ) : ℤ) = (p:ℤ)^r := by push_cast; linarith
    have h := val_pair_lt hab (by positivity) (by rw [Int.natAbs_natCast]; omega)
    rw [show ((((4*(i+1) : ℕ)) : ℤ) : ℚ) = ((4*(i+1) : ℕ) : ℚ) by push_cast; ring,
      show ((((4*j+1 : ℕ)) : ℤ) : ℚ) = ((4*j+1 : ℕ) : ℚ) by push_cast; ring,
      padicValRat.of_nat, padicValRat.of_nat] at h
    rw [← val_mul_four hm (show i+1 ≠ 0 by omega)]
    exact h
  rw [val_num_factor hm j i, n1, n2, n3]
  ring

/-- Lemma 3, valuation formula: at an even level every weight below the top node
has valuation exactly `3r - 2t`, where `t` is the valuation of the node. -/
lemma weight_val_even (hm : p % 4 = 3) {r m j : ℕ} (hN : 4*m+1 = p^r) (hj : j < m) :
    padicValRat p (weight m j) = 3*(r:ℤ) - 2*(multiplicity p (4*j+1) : ℤ) := by
  classical
  have hnum : ∀ i ∈ Finset.range m, (1 - node j / ((i:ℚ)+1)^2) ≠ 0 :=
    fun i _ => num_factor_ne j i
  have hden : ∀ i ∈ (Finset.range (m+1)).erase j, (1 - node j / node i) ≠ 0 :=
    fun i hi => den_factor_ne j i (Finset.ne_of_mem_erase hi)
  have hNum0 : (∏ i ∈ Finset.range m, (1 - node j / ((i:ℚ)+1)^2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hnum
  have hDen0 : (∏ i ∈ (Finset.range (m+1)).erase j, (1 - node j / node i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hden
  have hpre : ((-1:ℚ)^j * (4*(j:ℚ)+1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  -- the distinguished numerator index
  set i₀ := m - j - 1 with hi₀def
  have h₀ : i₀ + j + 1 = m := by omega
  have hmem₀ : i₀ ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hmemM : m ∈ (Finset.range (m+1)).erase j :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  -- the two reduced index sets match under reflection
  have hset : ((Finset.range (m+1)).erase j).erase m = (Finset.range m).erase j := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  -- prefactor
  have hpref : padicValRat p ((-1:ℚ)^j * (4*(j:ℚ)+1)) = (multiplicity p (4*j+1) : ℤ) := by
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) (by positivity), padicValRat.pow,
      show ((-1:ℚ)) = -(1:ℚ) by norm_num, padicValRat.neg, padicValRat.one, mul_zero, zero_add,
      show 4*(j:ℚ)+1 = ((4*j+1 : ℕ):ℚ) by push_cast; ring, padicValRat.of_nat]
  -- the paired factors have equal valuation
  have hpairs : (∑ i ∈ (Finset.range m).erase i₀,
        padicValRat p (1 - node j / ((i:ℚ)+1)^2)) =
      ∑ i ∈ (Finset.range m).erase j, padicValRat p (1 - node j / node i) := by
    apply Finset.sum_nbij' (fun i => m - 1 - i) (fun i => m - 1 - i)
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_range] at *
      omega
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_range] at *
      omega
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      omega
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      omega
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      exact (pair_val hm hN (show (m-1-i) + i + 1 = m by omega) (by omega)
        (by omega)).symm
  rw [weight_prod, padicValRat.div (mul_ne_zero hpre hNum0) hDen0,
    padicValRat.mul hpre hNum0, val_prod _ _ hnum, val_prod _ _ hden, hpref,
    ← Finset.add_sum_erase _ _ hmem₀, ← Finset.add_sum_erase _ _ hmemM, hset, hpairs,
    free_num_val hm hN h₀, top_den_val hm hN hj]
  ring

/-- Lemma 3 at the top node: every factor pairs off and only the prefactor remains. -/
lemma weight_val_top (hm : p % 4 = 3) {r m : ℕ} (hN : 4*m+1 = p^r) :
    padicValRat p (weight m m) = (r:ℤ) := by
  classical
  have hnum : ∀ i ∈ Finset.range m, (1 - node m / ((i:ℚ)+1)^2) ≠ 0 :=
    fun i _ => num_factor_ne m i
  have hden : ∀ i ∈ (Finset.range (m+1)).erase m, (1 - node m / node i) ≠ 0 :=
    fun i hi => den_factor_ne m i (Finset.ne_of_mem_erase hi)
  have hNum0 : (∏ i ∈ Finset.range m, (1 - node m / ((i:ℚ)+1)^2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hnum
  have hDen0 : (∏ i ∈ (Finset.range (m+1)).erase m, (1 - node m / node i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hden
  have hpre : ((-1:ℚ)^m * (4*(m:ℚ)+1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have hset : (Finset.range (m+1)).erase m = Finset.range m := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  have hpref : padicValRat p ((-1:ℚ)^m * (4*(m:ℚ)+1)) = (r:ℤ) := by
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) (by positivity), padicValRat.pow,
      show ((-1:ℚ)) = -(1:ℚ) by norm_num, padicValRat.neg, padicValRat.one, mul_zero, zero_add,
      show 4*(m:ℚ)+1 = ((4*m+1 : ℕ):ℚ) by push_cast; ring, padicValRat.of_nat, hN,
      Nat.multiplicity_prime_pow]
  have hpairs : (∑ i ∈ Finset.range m, padicValRat p (1 - node m / ((i:ℚ)+1)^2)) =
      ∑ i ∈ Finset.range m, padicValRat p (1 - node m / node i) := by
    apply Finset.sum_nbij' (fun i => m - 1 - i) (fun i => m - 1 - i)
    · intro i hi
      simp only [Finset.mem_range] at *
      omega
    · intro i hi
      simp only [Finset.mem_range] at *
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact (pair_val hm hN (show (m-1-i) + i + 1 = m by omega) le_rfl (by omega)).symm
  rw [weight_prod, padicValRat.div (mul_ne_zero hpre hNum0) hDen0,
    padicValRat.mul hpre hNum0, val_prod _ _ hnum, val_prod _ _ hden, hpref, hset] at *
  rw [hpairs]
  ring

/-- Lemma 3's valuation formula at every node of an even level. -/
lemma weight_val_even_all (hm : p % 4 = 3) {r m j : ℕ} (hN : 4*m+1 = p^r) (hj : j ≤ m) :
    padicValRat p (weight m j) = 3*(r:ℤ) - 2*(multiplicity p (4*j+1) : ℤ) := by
  rcases lt_or_eq_of_le hj with h | rfl
  · exact weight_val_even hm hN h
  · rw [weight_val_top hm hN, hN, Nat.multiplicity_prime_pow]
    ring

lemma small_mult {n : ℕ} (h : ¬ p^2 ∣ n) : (multiplicity p n : ℤ) ≤ 1 := by
  by_contra! he
  exact h ((pow_dvd_pow p (show 2 ≤ multiplicity p n by omega)).trans
    (pow_multiplicity_dvd p n))

/-- At an even level each weight at a node of valuation `< 2` is deep enough. -/
lemma even_unit_weight (hm : p % 4 = 3) {r i : ℕ} (hr : Even r)
    (hi : i ≤ p^r/4) (hdvd : ¬ p^2 ∣ 4*i+1) :
    Deep p (3*(r:ℤ)-2) (weight (p^r/4) i) := by
  right
  rw [weight_val_even_all hm (even_level hm hr) hi]
  have := small_mult (p := p) hdvd
  omega

lemma residual_bound (hm : p % 4 = 3) (m x : ℕ) (hx : p^2 ∣ 4*x+1) :
    Deep p (2 * (multiplicity p (4*x+1) : ℤ) - 2) (residual p m x - 1) := by
  have ht := (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one
    (show 4*x+1 ≠ 0 by omega)).mp hx
  have hk : 0 < 2 * (multiplicity p (4*x+1) : ℤ) - 2 := by omega
  have factor (y : ℚ) (hy : y ≠ 0) (hv : padicValRat p y ≤ 2) :
      Deep p (2 * (multiplicity p (4*x+1) : ℤ) - 2) (1 - node x / y - 1) := by
    rw [show 1 - node x / y - 1 = -(node x / y) by ring]
    apply Deep.neg
    right
    rw [padicValRat.div (by unfold node; positivity) hy, node_val hm]
    omega
  unfold residual
  apply Deep.quot hk
  · apply Deep.prod hk
    intro i hi
    apply factor _ (by positivity)
    have hb := small_mult (Finset.mem_filter.mp hi).2
    rw [padicValRat.pow, ← Nat.cast_succ, padicValRat.of_nat]
    norm_num
    omega
  · apply Deep.prod hk
    intro i hi
    apply factor _ (by unfold node; positivity)
    rw [node_val hm]
    have := small_mult (Finset.mem_filter.mp hi).2
    omega

end

lemma correction_bound {p : ℕ} [Fact p.Prime] {a u : ℚ} {k b : ℤ}
    (hk : 0 < k) (hu : Deep p k (u-1)) (hw : Deep p b (a*u)) :
    Deep p (b+k) (a*(u-1)) := by
  obtain ⟨hn, hv⟩ := hu.unit hk
  by_cases ha : a = 0
  · exact Or.inl (by rw [ha, zero_mul])
  by_cases he : u-1 = 0
  · exact Or.inl (by rw [he, mul_zero])
  have hb := hw.resolve_left (mul_ne_zero ha hn)
  rw [padicValRat.mul ha hn, hv, add_zero] at hb
  right
  rw [padicValRat.mul ha he]
  exact add_le_add hb (hu.resolve_left he)

lemma lift_mult {p : ℕ} [hp : Fact p.Prime] (hm : p % 4 = 3) (j : ℕ) :
    multiplicity p (4*liftIndex p j+1) = 2 + multiplicity p (4*j+1) := by
  rw [lift_eq p j hm, Nat.multiplicity_mul (pow_ne_zero 2 hp.out.ne_zero) (by omega),
    Nat.multiplicity_prime_pow]

/-- The even half of Lemma 6's second family: each descent correction is deep enough. -/
lemma even_second_sum {p : ℕ} [hp : Fact p.Prime] (hm : p % 4 = 3) {r : ℕ}
    (hr : Even r) (hr2 : 2 ≤ r) :
    ∀ j ∈ Finset.range (p^(r-2)/4+1),
      Deep p ((exponent r : ℕ) : ℤ) ((p:ℚ)^2 * weight (p^(r-2)/4) j *
        (residual p (p^r/4) (liftIndex p j) - 1)) := by
  intro j hj
  have hjle : j ≤ p^(r-2)/4 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hx : p^2 ∣ 4*liftIndex p j+1 := ⟨4*j+1, lift_eq p j hm⟩
  have hxle : liftIndex p j ≤ p^r/4 := (lift_bound p r j hm hr2).mpr hjle
  have hmx := lift_mult (p := p) hm j
  -- the lifted weight, at the exact valuation given by Lemma 3
  have hw : Deep p (3*(r:ℤ) - 4 - 2*(multiplicity p (4*j+1) : ℤ))
      ((p:ℚ)^2 * weight (p^(r-2)/4) j * residual p (p^r/4) (liftIndex p j)) := by
    rw [← weight_descent p r j hm hr2]
    right
    rw [weight_val_even_all hm (even_level hm hr) hxle, hmx]
    push_cast
    omega
  have hk : 0 < 2 * (multiplicity p (4*liftIndex p j+1) : ℤ) - 2 := by omega
  have h := correction_bound hk (residual_bound hm (p^r/4) _ hx) hw
  rw [exponent_even r hr hr2]
  refine h.mono ?_
  rw [hmx]
  push_cast
  omega

lemma odd_correction (p r j : ℕ) [hp : Fact p.Prime] (hm : p % 4 = 3) (hr : 2 ≤ r)
    (hw : Deep p ((r:ℤ)-1) (weight (p^r/4) (liftIndex p j))) :
    Deep p r ((p:ℚ)^2 * weight (p^(r-2)/4) j *
      (residual p (p^r/4) (liftIndex p j) - 1)) := by
  have hx : p^2 ∣ 4*liftIndex p j+1 := ⟨4*j+1, lift_eq p j hm⟩
  have ht := (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one
    (show 4*liftIndex p j+1 ≠ 0 by omega)).mp hx
  rw [weight_descent p r j hm hr] at hw
  have h := correction_bound (by omega) (residual_bound hm (p^r/4) _ hx) hw
  rcases h with h | h
  · exact Or.inl h
  · right
    omega


/-- The even half of Lemma 6's first family: every unit-level weight is deep enough. -/
lemma even_first_sum {p : ℕ} [Fact p.Prime] (hm : p % 4 = 3) {r : ℕ}
    (hr : Even r) (hr2 : 2 ≤ r) :
    ∀ i ∈ (Finset.range (p^r/4+1)).filter (fun i => ¬ p^2 ∣ 4*i+1),
      Deep p ((exponent r : ℕ) : ℤ) (weight (p^r/4) i) := by
  intro i hi
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
  rw [exponent_even r hr hr2]
  exact even_unit_weight hm hr (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hd

/-- Lemma 6 skeleton. The first family is bounded as a whole, since at the odd
levels only the cancellation of the sum, not any term-wise bound, is available. -/
lemma D_deep_sum (p r : ℕ) [Fact p.Prime] (hm : p % 4 = 3) (hr : 2 ≤ r) (e : ℤ)
    (h₁ : Deep p e (∑ i ∈ (Finset.range (p^r/4+1)).filter (fun i => ¬ p^2 ∣ 4*i+1),
      weight (p^r/4) i))
    (h₂ : ∀ j ∈ Finset.range (p^(r-2)/4+1),
      Deep p e ((p:ℚ)^2 * weight (p^(r-2)/4) j *
        (residual p (p^r/4) (liftIndex p j) - 1))) :
    Deep p e (D p r) := by
  rw [D_split p r hm hr]
  exact h₁.add (Deep.sum _ _ h₂)

/-- Lemma 6 skeleton with a term-wise bound on both families. -/
lemma D_deep (p r : ℕ) [Fact p.Prime] (hm : p % 4 = 3) (hr : 2 ≤ r) (e : ℤ)
    (h₁ : ∀ i ∈ (Finset.range (p^r/4+1)).filter (fun i => ¬ p^2 ∣ 4*i+1),
      Deep p e (weight (p^r/4) i))
    (h₂ : ∀ j ∈ Finset.range (p^(r-2)/4+1),
      Deep p e ((p:ℚ)^2 * weight (p^(r-2)/4) j *
        (residual p (p^r/4) (liftIndex p j) - 1))) :
    Deep p e (D p r) :=
  D_deep_sum p r hm hr e (Deep.sum _ _ h₁) h₂

/-- The conclusion of `main_theorem` is exactly `Deep` at the stated exponent. -/
lemma main_of_deep (p r : ℕ) (h : Deep p (exponent r : ℤ) (D p r)) :
    D p r = 0 ∨ (exponent r : ℤ) ≤ padicValRat p (D p r) := h

/-- Lemma 6 at the odd levels, reduced to two facts proved below:
`cancel` (`odd_first_sum`) is Lemma 5 together with the `t = 1` half of Lemma 4, and
`lower` (`weight_lower`) is Lemma 4's bound `r - 1` at the lifted (deep) nodes. -/
lemma odd_case (p r : ℕ) [Fact p.Prime] (hm : p % 4 = 3) (hr : 2 ≤ r) (hodd : ¬ Even r)
    (cancel : Deep p (r:ℤ) (∑ i ∈ (Finset.range (p^r/4+1)).filter
      (fun i => ¬ p^2 ∣ 4*i+1), weight (p^r/4) i))
    (lower : ∀ j ∈ Finset.range (p^(r-2)/4+1),
      Deep p ((r:ℤ)-1) (weight (p^r/4) (liftIndex p j))) :
    Deep p ((exponent r : ℕ) : ℤ) (D p r) := by
  rw [exponent_odd r hodd]
  exact D_deep_sum p r hm hr _ cancel
    (fun j hj => odd_correction p r j hm hr (lower j hj))

/-- Lemma 6 at the even levels, proved in full. -/
lemma even_case (p r : ℕ) [Fact p.Prime] (hm : p % 4 = 3) (hr : 2 ≤ r) (hev : Even r) :
    Deep p ((exponent r : ℕ) : ℤ) (D p r) :=
  D_deep p r hm hr _ (even_first_sum hm hev hr) (even_second_sum hm hev hr)

section Lucas
variable {p : ℕ} [hp : Fact p.Prime]

/-- Central binomial residues factor over the lowest digit (small digit). -/
lemma cb_small (q a : ℕ) (ha : 2*a < p) :
    ((q*p+a).centralBinom : ZMod p) = q.centralBinom * a.centralBinom := by
  have hp0 : 0 < p := hp.out.pos
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2*(q*p+a)) (k := q*p+a))
  have e1 : 2*(q*p+a) = 2*a + p*(2*q) := by ring
  have e2 : q*p+a = a + p*q := by ring
  have h1 : (2*(q*p+a)) % p = 2*a := by
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (2*(q*p+a)) / p = 2*q := by
    rw [e1, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt ha, zero_add]
  have h3 : (q*p+a) % p = a := by
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h4 : (q*p+a) / p = q := by
    rw [e2, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (by omega), zero_add]
  rw [h1, h2, h3, h4] at h
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose, h, Nat.cast_mul, mul_comm]

/-- A lowest digit above `(p-1)/2` kills the central binomial. -/
lemma cb_large (q a : ℕ) (ha : a < p) (ha2 : p ≤ 2*a) :
    ((q*p+a).centralBinom : ZMod p) = 0 := by
  have hp0 : 0 < p := hp.out.pos
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2*(q*p+a)) (k := q*p+a))
  have e1 : 2*(q*p+a) = (2*a-p) + p*(2*q+1) := by
    have : 2*a = (2*a-p) + p := by omega
    calc 2*(q*p+a) = 2*a + p*(2*q) := by ring
      _ = ((2*a-p)+p) + p*(2*q) := by rw [← this]
      _ = _ := by ring
  have h1 : (2*(q*p+a)) % p = 2*a-p := by
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : (q*p+a) % p = a := by
    rw [show q*p+a = a + p*q by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  rw [h1, h3, Nat.choose_eq_zero_of_lt (by omega : 2*a-p < a), zero_mul, Nat.cast_zero] at h
  rw [Nat.centralBinom_eq_two_mul_choose, h]

lemma sum_digits (n : ℕ) (F : ℕ → ZMod p) :
    ∑ j ∈ Finset.range (n*p), F j =
      ∑ q ∈ Finset.range n, ∑ a ∈ Finset.range p, F (q*p+a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

/-- Signed convolution of central binomials, weighted by a function of the index. -/
noncomputable def conv (p L : ℕ) (w : ℕ → ZMod p) : ZMod p :=
  ∑ j ∈ Finset.range (L+1),
    (-1)^j * (j.centralBinom : ZMod p) * ((L-j).centralBinom : ZMod p) * w j

/-- Peeling off the lowest digit of a convolution. -/
lemma conv_peel (H Q : ℕ) (hH : p = 2*H+1) (w : ℕ → ZMod p)
    (hw : ∀ q a, w (q*p+a) = w a) :
    conv p (Q*p+H) w = conv p H w * conv p Q (fun _ => 1) := by
  have hodd : (-1 : ZMod p)^p = -1 := Odd.neg_one_pow ⟨H, hH⟩
  let F : ℕ → ZMod p := fun j =>
    (-1)^j * (j.centralBinom : ZMod p) * ((Q*p+H-j).centralBinom : ZMod p) * w j
  have key : ∀ q ≤ Q, ∀ a < p, F (q*p+a) =
      if a < H+1 then ((-1)^a * (a.centralBinom : ZMod p) * ((H-a).centralBinom : ZMod p) * w a) *
        ((-1)^q * (q.centralBinom : ZMod p) * ((Q-q).centralBinom : ZMod p) * 1) else 0 := by
    intro q hq a ha
    simp only [F]
    split_ifs with h
    · have e : Q*p+H-(q*p+a) = (Q-q)*p+(H-a) := by
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hq
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ h)
        rw [hd, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.sub_eq_iff_eq_add]
        · ring
        · nlinarith
      rw [e, cb_small q a (by omega), cb_small (Q-q) (H-a) (by omega), hw, pow_add,
        mul_comm q p, pow_mul, hodd]
      ring
    · rw [cb_large q a ha (by omega)]
      ring
  have hext : conv p (Q*p+H) w = ∑ j ∈ Finset.range ((Q+1)*p), F j := by
    unfold conv
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_range] at *
      rw [Nat.succ_mul]
      omega
    · intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      rw [Nat.succ_mul] at hj
      have ej : j = Q*p + (j-Q*p) := by omega
      have hz : (j.centralBinom : ZMod p) = 0 := by
        rw [ej]
        exact cb_large Q _ (by omega) (by omega)
      rw [hz]
      ring
  rw [hext, sum_digits]
  unfold conv
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  have hsub : Finset.range (H+1) ⊆ Finset.range p := by
    intro a ha
    simp only [Finset.mem_range] at *
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro q hq
    have ha' := Finset.mem_range.mp ha
    rw [key q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) a (by omega), if_pos ha']
  · intro a ha ha'
    apply Finset.sum_eq_zero
    intro q hq
    rw [key q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) a (Finset.mem_range.mp ha),
      if_neg (by simpa using ha')]

/-- At an odd length the unweighted convolution vanishes by reflection. -/
lemma conv_odd (H : ℕ) (hH : Odd H) : conv p H (fun _ => 1) = 0 := by
  have h := digit_cancel (fun n => (n.centralBinom : ℚ)) H hH
  have hz : (∑ q ∈ Finset.range (H+1), (-1 : ℤ)^q * (q.centralBinom : ℤ) *
      ((H-q).centralBinom : ℤ)) = 0 := by exact_mod_cast h
  have := congrArg (Int.cast : ℤ → ZMod p) hz
  push_cast at this
  simpa [conv] using this

/-- Lemma 5 modulo `p`, over the full range. The inverse of zero is zero, so
the nodes with `p ∣ L - 2j` are excluded automatically. -/
lemma conv_inv (H Q : ℕ) (hH : p = 2*H+1) (ho : Odd H) (L : ℕ)
    (hL : L = (Q*p+H)*p+H) :
    conv p L (fun j => ((L:ZMod p) - 2*j)⁻¹) = 0 := by
  rw [hL, conv_peel H (Q*p+H) hH _ (by intro q a; simp),
    conv_peel H Q hH _ (by intros; rfl), conv_odd H ho]
  ring

/-- Lemma 5 modulo `p`, over the nodes: half of the reflected sum. -/
lemma half_sum (m : ℕ) (h2 : (2 : ZMod p) ≠ 0)
    (h : conv p (2*m+1) (fun j => (((2*m+1 : ℕ):ZMod p) - 2*j)⁻¹) = 0) :
    ∑ j ∈ Finset.range (m+1), (-1)^j * (j.centralBinom : ZMod p) *
      ((2*m+1-j).centralBinom : ZMod p) * (((2*m+1 : ℕ):ZMod p) - 2*j)⁻¹ = 0 := by
  set f : ℕ → ZMod p := fun j => (-1)^j * (j.centralBinom : ZMod p) *
      ((2*m+1-j).centralBinom : ZMod p) * (((2*m+1 : ℕ):ZMod p) - 2*j)⁻¹ with hf
  have hr : ∀ j ∈ Finset.range (m+1), f (m+1+(m+1-1-j)) = f j := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    have e : m+1+(m+1-1-j) = 2*m+1-j := by omega
    have e2 : 2*m+1-(2*m+1-j) = j := by omega
    have hs : (-1 : ZMod p)^(2*m+1-j) = -(-1)^j := by
      have : (-1 : ZMod p)^(2*m+1-j) * (-1)^j = -1 := by
        rw [← pow_add, show 2*m+1-j+j = 2*m+1 by omega, Odd.neg_one_pow ⟨m, rfl⟩]
      have hq : (-1 : ZMod p)^j * (-1)^j = 1 := by
        rw [← mul_pow]; simp
      calc (-1 : ZMod p)^(2*m+1-j) = (-1 : ZMod p)^(2*m+1-j) * ((-1)^j * (-1)^j) := by
            rw [hq, mul_one]
        _ = ((-1 : ZMod p)^(2*m+1-j) * (-1)^j) * (-1)^j := by ring
        _ = _ := by rw [this]; ring
    have hc : ((2*m+1 : ℕ):ZMod p) - 2*((2*m+1-j : ℕ):ZMod p) =
        -(((2*m+1 : ℕ):ZMod p) - 2*j) := by
      rw [Nat.cast_sub (by omega)]; ring
    simp only [hf]
    rw [e, e2, hs, hc, inv_neg]
    ring
  have hsum : conv p (2*m+1) (fun j => (((2*m+1 : ℕ):ZMod p) - 2*j)⁻¹) =
      ∑ j ∈ Finset.range (m+1), f j + ∑ j ∈ Finset.range (m+1), f j := by
    unfold conv
    rw [show 2*m+1+1 = (m+1)+(m+1) by ring, Finset.sum_range_add]
    congr 1
    rw [← Finset.sum_range_reflect (fun x => f (m+1+x))]
    exact Finset.sum_congr rfl hr
  rw [hsum, ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left h2

end Lucas

section Kummer
variable {p : ℕ} [hp : Fact p.Prime]

/-- Kummer: injecting carries bounds the valuation of a central binomial below. -/
lemma cb_val (n c : ℕ) (e : ℕ → ℕ) (hinj : Set.InjOn e (Finset.range c))
    (h1 : ∀ i < c, 1 ≤ e i) (hc : ∀ i < c, p^(e i) ≤ 2*(n % p^(e i))) :
    c ≤ multiplicity p n.centralBinom := by
  have hk := multiplicity_choose' (p := p) (n := n) (k := n) (b := Nat.log p (n+n) + 1)
    (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hk]
  rw [← Finset.card_range c]
  apply Finset.card_le_card_of_injOn e _ hinj
  intro i hi
  have hi' : i < c := by simpa using hi
  have hci := hc i hi'
  have hpow : 0 < p^(e i) := pow_pos hp.out.pos _
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq]
  refine ⟨⟨h1 i hi', ?_⟩, by omega⟩
  apply Nat.lt_succ_of_le
  have hmod : n % p^(e i) ≤ n := Nat.mod_le _ _
  exact Nat.le_log_of_pow_le hp.out.one_lt (by omega)

/-- If `p^t ∣ 4n+1` then every odd level up to `t` carries. -/
lemma cb_val_node (hm : p % 4 = 3) (n t : ℕ) (h : p^t ∣ 4*n+1) :
    t ≤ 2 * multiplicity p n.centralBinom := by
  have := cb_val (p := p) n ((t+1)/2) (fun i => 2*i+1) (by intro a _ b _ h; simp at h; exact h)
    (by intros; omega) (by
      intro i hi
      have hd : p^(2*i+1) ∣ 4*n+1 := (pow_dvd_pow p (by omega)).trans h
      have h3 : p^(2*i+1) % 4 = 3 := pow_mod_four_odd hm (by simp)
      set d := p^(2*i+1)
      have hd' : d ∣ 4*(n % d)+1 := by
        have h4 : 4*n+1 = 4*(n%d)+1 + d*(4*(n/d)) := by
          have := Nat.mod_add_div n d
          calc 4*n+1 = 4*(n%d + d*(n/d))+1 := by rw [this]
            _ = _ := by ring
        rw [h4] at hd
        exact (Nat.dvd_add_left (Dvd.intro _ rfl)).mp hd
      obtain ⟨c, hc⟩ := hd'
      have hcc : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 2 := by
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> omega
      have : d*3 ≤ d*c := Nat.mul_le_mul_left d (by omega)
      show d ≤ 2*(n%d)
      omega)
  omega

/-- At an odd level `4m+3 = p^r` every positive even level below `r` carries. -/
lemma cb_val_top (hm : p % 4 = 3) (m r : ℕ) (h : 4*m+3 = p^r) :
    r ≤ 2 * multiplicity p m.centralBinom + 1 := by
  have := cb_val (p := p) m ((r-1)/2) (fun i => 2*i+2)
    (by intro a _ b _ h; simp at h; exact h)
    (by intros; omega) (by
      intro i hi
      have hd : p^(2*i+2) ∣ 4*m+3 := h ▸ pow_dvd_pow p (by omega)
      have h3 : p^(2*i+2) % 4 = 1 := pow_mod_four hm ⟨i+1, by ring⟩
      have h9 : p^2 ≤ p^(2*i+2) := Nat.pow_le_pow_right hp.out.pos (by omega)
      have h9' : 3^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
      set d := p^(2*i+2)
      have hd' : d ∣ 4*(m % d)+3 := by
        have h4 : 4*m+3 = 4*(m%d)+3 + d*(4*(m/d)) := by
          have := Nat.mod_add_div m d
          calc 4*m+3 = 4*(m%d + d*(m/d))+3 := by rw [this]
            _ = _ := by ring
        rw [h4] at hd
        exact (Nat.dvd_add_left (Dvd.intro _ rfl)).mp hd
      obtain ⟨c, hc⟩ := hd'
      have hcc : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 2 := by
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> omega
      have : d*3 ≤ d*c := Nat.mul_le_mul_left d (by omega)
      show d ≤ 2*(m%d)
      omega)
  have hodd : ¬ Even r := by
    intro he
    have := pow_mod_four hm he
    omega
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨s, rfl⟩ := hodd
  omega

end Kummer

section NearRel
variable {p : ℕ} [hp : Fact p.Prime]

lemma Deep.mul {x y : ℚ} {k l : ℤ} (hx : Deep p k x) (hy : Deep p l y) :
    Deep p (k+l) (x*y) := by
  by_cases h1 : x = 0
  · exact Or.inl (by rw [h1, zero_mul])
  by_cases h2 : y = 0
  · exact Or.inl (by rw [h2, mul_zero])
  right
  rw [padicValRat.mul h1 h2]
  exact add_le_add (hx.resolve_left h1) (hy.resolve_left h2)

lemma deep_int (z : ℤ) : Deep p 0 (z:ℚ) := by
  right
  rw [padicValRat.of_int]
  positivity

lemma deep_nat (n : ℕ) : Deep p (multiplicity p n : ℤ) (n:ℚ) := by
  right
  rw [padicValRat.of_nat]

/-- `x` equals `y` up to a factor congruent to one modulo `p`. -/
def Near (p : ℕ) (x y : ℚ) : Prop := ∃ e : ℚ, Deep p 1 (e-1) ∧ x = y*e

lemma Near.refl (x : ℚ) : Near p x x := ⟨1, Or.inl (by ring), by ring⟩

lemma Deep.one_mul {e f : ℚ} (he : Deep p 1 (e-1)) (hf : Deep p 1 (f-1)) :
    Deep p 1 (e*f-1) := by
  obtain ⟨hn, hv⟩ := he.unit one_pos
  rw [show e*f-1 = (e-1) + e*(f-1) by ring]
  refine he.add ?_
  have : Deep p 0 e := Or.inr hv.ge
  simpa using this.mul hf

lemma Near.mul {x y x' y' : ℚ} (h : Near p x y) (h' : Near p x' y') :
    Near p (x*x') (y*y') := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := h'
  exact ⟨e*f, he.one_mul hf, by ring⟩

lemma Near.div {x y x' y' : ℚ} (h : Near p x y) (h' : Near p x' y') :
    Near p (x/x') (y/y') := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := h'
  exact ⟨e/f, he.quot one_pos hf, by rw [mul_div_mul_comm]⟩

lemma Near.symm {x y : ℚ} (h : Near p x y) : Near p y x := by
  obtain ⟨e, he, rfl⟩ := h
  have hn := (he.unit one_pos).1
  refine ⟨1/e, Deep.quot one_pos (Or.inl (by ring)) he, ?_⟩
  field_simp

lemma Near.prod (s : Finset ℕ) (f g : ℕ → ℚ) (h : ∀ i ∈ s, Near p (f i) (g i)) :
    Near p (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Near.refl (p := p) 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma Near.deep {x y : ℚ} {k : ℤ} (h : Near p x y) (hy : Deep p k y) : Deep p k x := by
  obtain ⟨e, he, rfl⟩ := h
  have : Deep p 0 e := Or.inr (he.unit one_pos).2.ge
  simpa using hy.mul this

lemma deep_two_pow (hm : p % 4 = 3) (n : ℕ) : Deep p 0 (1/(2:ℚ)^n) := by
  right
  rw [padicValRat.div one_ne_zero (by positivity), padicValRat.one, padicValRat.pow, val_two hm]
  simp

/-- Shifting twice a small integer by a multiple of `p^r` is a unit change. -/
lemma near_lin (hm : p % 4 = 3) {r : ℕ} (b e : ℤ) (hb : b ≠ 0) (hlt : b.natAbs < p^r) :
    Near p (2*(b:ℚ) + e*(p:ℚ)^r) (2*(b:ℚ)) := by
  have hbq : (b:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hv := val_lt_of_abs_lt hb hlt
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨1 + e*((p:ℚ)^r/(2*b)), ?_, by field_simp⟩
  rw [show 1 + e*((p:ℚ)^r/(2*b)) - 1 = e*((p:ℚ)^r/(2*b)) by ring]
  have h1 : Deep p 1 ((p:ℚ)^r/(2*b)) := by
    right
    rw [padicValRat.div (pow_ne_zero _ hp0) (mul_ne_zero two_ne_zero hbq),
      padicValRat.mul two_ne_zero hbq, val_two hm, val_pow_self, padicValRat.of_int]
    omega
  simpa using (deep_int (p := p) e).mul h1

end NearRel

section Closed

/-- Odd double factorial as a rational product. -/
noncomputable def oo (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (2*(i:ℚ)+1)

lemma oo_pos (n : ℕ) : 0 < oo n := Finset.prod_pos (fun i _ => by positivity)

lemma oo_succ (n : ℕ) : oo (n+1) = oo n * (2*n+1) := Finset.prod_range_succ _ _

lemma cb_oo (n : ℕ) : (n.centralBinom : ℚ) * n.factorial = 2^n * oo n := by
  induction n with
  | zero => simp [oo]
  | succ n ih =>
    have h : ((n:ℚ)+1) * ((n+1).centralBinom : ℚ) = 2*(2*n+1)*n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [oo_succ, Nat.factorial_succ, pow_succ]
    push_cast
    calc _ = (((n:ℚ)+1) * ((n+1).centralBinom : ℚ)) * n.factorial := by ring
      _ = 2*(2*n+1)*((n.centralBinom : ℚ) * n.factorial) := by rw [h]; ring
      _ = _ := by rw [ih]; ring

lemma prod_oo (a m : ℕ) :
    (∏ i ∈ Finset.range m, (2*(i:ℚ)+2*a+3)) * (oo a * (2*a+1)) = oo (a+1+m) := by
  have h : oo (a+1+m) = oo (a+1) * ∏ i ∈ Finset.range m, (2*((a+1+i:ℕ):ℚ)+1) :=
    Finset.prod_range_add _ _ _
  rw [← oo_succ, h, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intros; push_cast; ring

lemma prod_oo_neg (a : ℕ) :
    ∏ i ∈ Finset.range a, (2*((i:ℚ)-a)+1) = (-1)^a * oo a := by
  induction a with
  | zero => simp [oo]
  | succ a ih =>
    rw [Finset.prod_range_succ', oo_succ, pow_succ]
    have : ∏ i ∈ Finset.range a, (2*(((i+1:ℕ):ℚ)-((a+1:ℕ):ℚ))+1) = (-1)^a * oo a := by
      rw [← ih]
      apply Finset.prod_congr rfl
      intros; push_cast; ring
    rw [this]
    push_cast
    ring

lemma prod_oo_mid (a j : ℕ) :
    ∏ i ∈ Finset.range (a+j), (2*((i:ℚ)-a)+1) = (-1)^a * oo a * oo j := by
  rw [Finset.prod_range_add, prod_oo_neg]
  congr 1
  apply Finset.prod_congr rfl
  intros; push_cast; ring

lemma prod_neg_fact (j : ℕ) :
    ∏ i ∈ Finset.range j, ((i:ℚ)-j) = (-1)^j * j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ, pow_succ]
    have : ∏ i ∈ Finset.range j, (((i+1:ℕ):ℚ)-((j+1:ℕ):ℚ)) = (-1)^j * j.factorial := by
      rw [← ih]
      apply Finset.prod_congr rfl
      intros; push_cast; ring
    rw [this]
    push_cast
    ring

lemma prod_fact (c n : ℕ) :
    (∏ i ∈ Finset.range n, ((c:ℚ)+1+i)) * c.factorial = (c+n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, ← add_assoc, Nat.factorial_succ]
    push_cast
    ring

lemma prod_erase_split (j a : ℕ) (f : ℕ → ℚ) :
    ∏ i ∈ (Finset.range (j+a+1)).erase j, f i =
      (∏ i ∈ Finset.range j, f i) * ∏ i ∈ Finset.range a, f (j+1+i) := by
  let g : ℕ → ℚ := fun i => if i = j then 1 else f i
  have h1 : ∏ i ∈ (Finset.range (j+a+1)).erase j, f i = ∏ i ∈ Finset.range (j+a+1), g i := by
    rw [← Finset.mul_prod_erase _ g (Finset.mem_range.mpr (by omega : j < j+a+1))]
    simp only [g, ite_true, one_mul]
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.ne_of_mem_erase hi]
  rw [h1, show j+a+1 = (j+1)+a by ring, Finset.prod_range_add, Finset.prod_range_succ]
  congr 1
  · have : g j = 1 := by simp [g]
    rw [this, mul_one]
    apply Finset.prod_congr rfl
    intro i hi
    simp [g, (Finset.mem_range.mp hi).ne]
  · apply Finset.prod_congr rfl
    intro i _
    simp [g, show j+1+i ≠ j by omega]

lemma prod_diff (j a : ℕ) :
    ∏ i ∈ (Finset.range (j+a+1)).erase j, ((i:ℚ)-j) =
      (-1)^j * j.factorial * a.factorial := by
  rw [prod_erase_split, prod_neg_fact]
  congr 1
  have h := prod_fact 0 a
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add] at h
  rw [← h]
  apply Finset.prod_congr rfl
  intros; push_cast; ring

lemma prod_refl_sum (j a : ℕ) :
    (∏ i ∈ (Finset.range (j+a+1)).erase j, (2*((j:ℚ)+a)+1-i-j)) * (2*a+1) * a.factorial =
      (a+(j+a+1)).factorial := by
  have h := Finset.mul_prod_erase (Finset.range (j+a+1)) (fun i : ℕ => 2*((j:ℚ)+a)+1-i-j)
    (Finset.mem_range.mpr (by omega : j < j+a+1))
  have h2 : (2*((j:ℚ)+a)+1-j-j) = 2*a+1 := by ring
  simp only [h2] at h
  rw [mul_comm (∏ i ∈ _, _), h, ← Finset.prod_range_reflect, ← prod_fact]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hi := Finset.mem_range.mp hi
  have : ((j+a+1-1-i : ℕ):ℚ) = (j:ℚ)+a-i := by
    rw [show j+a+1-1-i = (j+a)-i by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [this]
  ring

/-- The constant of Lemma 4. -/
noncomputable def KK (m : ℕ) : ℚ :=
  -((∏ i ∈ Finset.range (m+1), (4*(i:ℚ)+1))^2 / (∏ i ∈ Finset.range m, (4*(i:ℚ)+4))^2) /
    (2 * 4^m * 2^(2*m+1))

/-- The model weight of Lemma 4, without its constant. -/
noncomputable def model (m j : ℕ) : ℚ :=
  (-1)^j * (j.centralBinom : ℚ) * ((2*m+1-j).centralBinom : ℚ) / (2*(m:ℚ)+1-2*j)

lemma weight_expand (m j : ℕ) (hj : j ≤ m) :
    weight m j = (-1)^j *
      ((∏ i ∈ Finset.range (m+1), (4*(i:ℚ)+1))^2 / (∏ i ∈ Finset.range m, (4*(i:ℚ)+4))^2) *
      ((∏ i ∈ Finset.range m, ((4*(i:ℚ)-4*j+3) * (4*(i:ℚ)+4*j+5))) /
      ((4*(j:ℚ)+1) * ∏ i ∈ (Finset.range (m+1)).erase j,
        ((4*(i:ℚ)-4*j) * (4*(i:ℚ)+4*j+2)))) := by
  rw [weight_prod]
  simp only [factor_num, factor_den, Finset.prod_div_distrib, Finset.prod_pow]
  rw [← Finset.mul_prod_erase (Finset.range (m+1)) (fun i : ℕ => 4*(i:ℚ)+1)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  have h1 : (∏ i ∈ (Finset.range (m+1)).erase j, (4*(i:ℚ)+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have h2 : (∏ i ∈ Finset.range m, (4*(i:ℚ)+4)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have h3 : (4*(j:ℚ)+1) ≠ 0 := by positivity
  have h4 : (∏ i ∈ (Finset.range (m+1)).erase j,
        ((4*(i:ℚ)-4*j) * (4*(i:ℚ)+4*j+2))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    refine mul_ne_zero (fun h => Finset.ne_of_mem_erase hi ?_) (by positivity)
    exact_mod_cast (show (i:ℚ) = j by linarith)
  field_simp

lemma closed_algebra (s t P Q d cj cl oa oj ol fj fa fl x1 x2 z1 z2 : ℚ) (m u v : ℕ)
    (hs : s*s = 1) (ht : t*t = 1) (hst : (-1:ℚ)^m = s*t)
    (hd : d ≠ 0) (hoa : oa ≠ 0) (hfj : fj ≠ 0) (hfa : fa ≠ 0) (hfl : fl ≠ 0)
    (h1 : x1*(oa*d) = ol) (h2 : x2 = t*oa*oj) (h3 : z1 = s*fj*fa) (h4 : z2*d*fa = fl)
    (hc : cj*fj = 2^u*oj) (hl : cl*fl = 2^v*ol) :
    s*P*(4^m*(x1*x2)/((2*(-d))*((-16)^m*(z1*z2)))) =
      -P/(2*4^m*2^(u+v)) * (s*cj*cl/d) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have e1 : x1 = ol/(oa*d) := by field_simp; linarith
  have e2 : z2 = fl/(d*fa) := by field_simp; linarith
  have e3 : cj = 2^u*oj/fj := by field_simp; linarith
  have e4 : cl = 2^v*ol/fl := by field_simp; linarith
  have e5 : (-16:ℚ)^m = s*t*(4^m*4^m) := by
    rw [← hst, ← mul_pow, ← mul_pow]; norm_num
  rw [e1, h2, h3, e2, e3, e4, e5, pow_add]
  have h4m : (4:ℚ)^m ≠ 0 := by positivity
  have hu : (2:ℚ)^u ≠ 0 := by positivity
  have hv : (2:ℚ)^v ≠ 0 := by positivity
  generalize (4:ℚ)^m = q at *
  generalize (2:ℚ)^u = a at *
  generalize (2:ℚ)^v = b at *
  have hs2 : s^2 = 1 := by rw [pow_two, hs]
  field_simp
  rw [hs2]
  ring

lemma closed_form (m j : ℕ) (hj : j ≤ m) :
    (-1)^j *
      ((∏ i ∈ Finset.range (m+1), (4*(i:ℚ)+1))^2 / (∏ i ∈ Finset.range m, (4*(i:ℚ)+4))^2) *
      ((∏ i ∈ Finset.range m, ((2*((2*(i:ℚ)+2*(m-j)+3))) * (2*(2*((i:ℚ)+j-m)+1)))) /
      ((2*(-(2*(m:ℚ)+1-2*j))) * ∏ i ∈ (Finset.range (m+1)).erase j,
        ((4*(i:ℚ)-4*j) * (2*(-2*(2*(m:ℚ)+1-i-j)))))) = KK m * model m j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hX : (∏ i ∈ Finset.range (j+a),
      ((2*((2*(i:ℚ)+2*(((j+a:ℕ):ℚ)-j)+3))) * (2*(2*((i:ℚ)+j-((j+a:ℕ):ℚ))+1)))) =
      4^(j+a) * ((∏ i ∈ Finset.range (j+a), (2*(i:ℚ)+2*a+3)) *
        ∏ i ∈ Finset.range (a+j), (2*((i:ℚ)-a)+1)) := by
    rw [add_comm a j, ← Finset.prod_mul_distrib]
    have h4 : (4:ℚ)^(j+a) = ∏ _i ∈ Finset.range (j+a), (4:ℚ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [h4, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intros; push_cast; ring
  have hcard : ((Finset.range (j+a+1)).erase j).card = j+a := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega
  have hZ : (∏ i ∈ (Finset.range (j+a+1)).erase j,
      ((4*(i:ℚ)-4*j) * (2*(-2*(2*((j+a:ℕ):ℚ)+1-i-j))))) =
      (-16)^(j+a) * ((∏ i ∈ (Finset.range (j+a+1)).erase j, ((i:ℚ)-j)) *
        ∏ i ∈ (Finset.range (j+a+1)).erase j, (2*((j:ℚ)+a)+1-i-j)) := by
    rw [← Finset.prod_mul_distrib]
    have h4 : (-16:ℚ)^(j+a) = ∏ _i ∈ (Finset.range (j+a+1)).erase j, (-16:ℚ) := by
      rw [Finset.prod_const, hcard]
    rw [h4, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intros; push_cast; ring
  have hd : 2*((j+a:ℕ):ℚ)+1-2*j = 2*a+1 := by push_cast; ring
  have hL : 2*(j+a)+1-j = a+1+(j+a) := by omega
  have hpow : 2*(j+a)+1 = j + (a+1+(j+a)) := by omega
  unfold KK model
  rw [hX, hZ, hd, hL, hpow]
  have sq (n : ℕ) : (-1:ℚ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  refine (closed_algebra ((-1)^j) ((-1)^a) _ 1 (2*a+1) _ _ (oo a) (oo j) (oo (a+1+(j+a)))
    j.factorial a.factorial (a+1+(j+a)).factorial _ _ _ _ (j+a) j (a+1+(j+a))
    (sq j) (sq a) (pow_add _ _ _) (by positivity) (oo_pos a).ne'
    (by positivity) (by positivity) (by positivity) (prod_oo a (j+a)) (prod_oo_mid a j)
    (prod_diff j a) ?_ (cb_oo j) (cb_oo _))
  rw [prod_refl_sum, show a+(j+a+1) = a+1+(j+a) by ring]

end Closed

section Approx
variable {p : ℕ} [hp : Fact p.Prime]

/-- Lemma 4: the weight is the model weight up to a factor `1 mod p`. -/
lemma weight_near (hm : p % 4 = 3) {r m j : ℕ} (hN : 4*m+3 = p^r) (hj : j ≤ m) :
    Near p (weight m j) (KK m * model m j) := by
  have hNQ : (p:ℚ)^r = 4*m+3 := by exact_mod_cast hN.symm
  rw [weight_expand m j hj, ← closed_form m j hj]
  refine (Near.refl _).mul (Near.div (Near.prod _ _ _ ?_) (Near.mul ?_ (Near.prod _ _ _ ?_)))
  · intro i hi
    have hi := Finset.mem_range.mp hi
    apply Near.mul
    · have h := near_lin (p := p) hm (r := r) (2*i+2*(m-j)+3) (-1) (by omega) (by omega)
      rw [hNQ] at h
      push_cast at h
      convert h using 1; ring
    · have h := near_lin (p := p) hm (r := r) (2*(i+j-m)+1) 1 (by omega) (by omega)
      rw [hNQ] at h
      push_cast at h
      convert h using 1; ring
  · have h := near_lin (p := p) hm (r := r) (-(2*m+1-2*j)) 1 (by omega) (by omega)
    rw [hNQ] at h
    push_cast at h
    convert h using 1; ring
  · intro i hi
    have hi := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
    refine (Near.refl _).mul ?_
    have h := near_lin (p := p) hm (r := r) (-2*(2*m+1-i-j)) 2 (by omega) (by omega)
    rw [hNQ] at h
    push_cast at h
    convert h using 1; ring

lemma KK_deep (hm : p % 4 = 3) {r m : ℕ} (hN : 4*m+3 = p^r) :
    Deep p (2*(multiplicity p m.centralBinom : ℤ)) (KK m) := by
  have hNQ : (p:ℚ)^r = 4*m+3 := by exact_mod_cast hN.symm
  have hP : Near p (∏ i ∈ Finset.range (m+1), (4*(i:ℚ)+1)) ((-2)^(m+1) * oo (m+1)) := by
    have e : (-2:ℚ)^(m+1) * oo (m+1) =
        ∏ i ∈ Finset.range (m+1), (2*(-(2*((m:ℚ)-i)+1))) := by
      rw [← Finset.prod_range_reflect]
      nth_rw 1 [← Finset.card_range (m+1)]
      rw [oo, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [show m+1-1-i = m-i by omega, Nat.cast_sub (by omega)]
      ring
    rw [e]
    apply Near.prod
    intro i hi
    have hi := Finset.mem_range.mp hi
    have h := near_lin (p := p) hm (r := r) (-(2*(m-i)+1)) 1 (by omega) (by omega)
    rw [hNQ] at h
    push_cast at h
    convert h using 1; ring
  have hQ : (∏ i ∈ Finset.range m, (4*(i:ℚ)+4)) = 4^m * m.factorial := by
    have h := prod_fact 0 m
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add] at h
    rw [← h]
    nth_rw 2 [← Finset.card_range m]
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intros; push_cast; ring
  have hR : Deep p (multiplicity p m.centralBinom : ℤ)
      ((∏ i ∈ Finset.range (m+1), (4*(i:ℚ)+1)) / m.factorial) := by
    refine (hP.div (Near.refl _)).deep ?_
    have hc := cb_oo m
    have hf : (m.factorial : ℚ) ≠ 0 := by positivity
    have e : (-2:ℚ)^(m+1) * oo (m+1) / m.factorial =
        ((((-1)^(m+1)*2*(2*m+1) : ℤ)):ℚ) * m.centralBinom := by
      rw [oo_succ, div_eq_iff hf]
      push_cast
      rw [show (-2:ℚ) = (-1)*2 by norm_num, mul_pow, pow_succ (2:ℚ)]
      linear_combination (-(-1:ℚ)^(m+1)*2*(2*m+1)) * hc
    rw [e]
    have h := (deep_int (p := p) ((-1)^(m+1)*2*(2*m+1))).mul (deep_nat m.centralBinom)
    rwa [zero_add] at h
  have h4 : (4:ℚ)^m = 2^(2*m) := by rw [pow_mul]; norm_num
  have e : KK m = -((((∏ i ∈ Finset.range (m+1), (4*(i:ℚ)+1)) / m.factorial) *
      ((∏ i ∈ Finset.range (m+1), (4*(i:ℚ)+1)) / m.factorial)) *
        (1/2^(2*m+2*m+1+2*m+(2*m+1)))) := by
    unfold KK
    rw [hQ, h4]
    have hf : (m.factorial : ℚ) ≠ 0 := by positivity
    simp only [pow_add]
    field_simp
  rw [e]
  apply Deep.neg
  have h := (hR.mul hR).mul (deep_two_pow (p := p) hm (2*m+2*m+1+2*m+(2*m+1)))
  refine h.mono (by omega)

/-- The valuation of the linear denominator is that of the node. -/
lemma denom_deep (hm : p % 4 = 3) {r m j : ℕ} (hN : 4*m+3 = p^r) (hj : j ≤ m) :
    Deep p (-(multiplicity p (4*j+1) : ℤ)) (1/(2*(m:ℚ)+1-2*j)) := by
  have hNQ : (p:ℚ)^r = 4*m+3 := by exact_mod_cast hN.symm
  have h := near_lin (p := p) hm (r := r) (-(2*m+1-2*j)) 1 (by omega) (by omega)
  rw [hNQ] at h
  push_cast at h
  have h2 : Near p (4*(j:ℚ)+1) (2*(-(2*(m:ℚ)+1-2*j))) := by
    convert h using 1; ring
  have h3 := (Near.refl (p := p) (-2)).div h2.symm
  have hd : (2*(m:ℚ)+1-2*j) ≠ 0 := by
    have : (j:ℚ) ≤ m := by exact_mod_cast hj
    intro h; linarith
  have e : (1/(2*(m:ℚ)+1-2*j)) = (-2)/(2*(-(2*(m:ℚ)+1-2*j))) := by
    field_simp
  rw [e]
  apply h3.deep
  have h4 : (4*(j:ℚ)+1) = ((4*j+1:ℕ):ℚ) := by push_cast; ring
  right
  rw [h4, padicValRat.div (by norm_num) (by positivity), padicValRat.neg, val_two hm,
    padicValRat.of_nat]
  omega

lemma model_deep (hm : p % 4 = 3) {r m j : ℕ} (hN : 4*m+3 = p^r) (hj : j ≤ m) :
    Deep p ((multiplicity p j.centralBinom : ℤ) + multiplicity p (2*m+1-j).centralBinom
      - multiplicity p (4*j+1)) (model m j) := by
  have h := (((deep_int (p := p) ((-1)^j)).mul (deep_nat j.centralBinom)).mul (deep_nat (2*m+1-j).centralBinom)).mul (denom_deep hm hN hj)
  have e : model m j = ((((-1)^j : ℤ):ℚ) * j.centralBinom) * (2*m+1-j).centralBinom *
      (1/(2*(m:ℚ)+1-2*j)) := by
    unfold model; push_cast; ring
  rw [e]
  exact h.mono (by omega)

/-- Transfer of a vanishing sum of fractions in `ZMod p` to the rationals. -/
lemma deep_of_zmod (s : Finset ℕ) (c d : ℕ → ℤ) (hd : ∀ i ∈ s, ¬ (p:ℤ) ∣ d i)
    (h : ∑ i ∈ s, (c i : ZMod p) * (d i : ZMod p)⁻¹ = 0) :
    Deep p 1 (∑ i ∈ s, (c i : ℚ) / d i) := by
  have deep_dvd (z : ℤ) (hz : (p:ℤ) ∣ z) : Deep p 1 (z:ℚ) := by
    obtain ⟨w, rfl⟩ := hz
    have h1 : Deep p 1 (p:ℚ) := Or.inr (by rw [padicValRat.self hp.out.one_lt])
    push_cast
    simpa using h1.mul (deep_int w)
  let e : ℕ → ℤ := fun i => (((d i : ZMod p)⁻¹).val : ℤ)
  have he : ∀ i, ((e i : ℤ) : ZMod p) = (d i : ZMod p)⁻¹ := by
    intro i; simp [e]
  have h1 : Deep p 1 (((∑ i ∈ s, c i * e i : ℤ)) : ℚ) := by
    apply deep_dvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa only [he] using h
  have h2 : Deep p 1 (∑ i ∈ s, ((c i : ℚ) / d i - c i * e i)) := by
    apply Deep.sum
    intro i hi
    have hdi := hd i hi
    have hd0 : d i ≠ 0 := by intro h0; exact hdi (h0 ▸ dvd_zero _)
    have hdq : (d i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
    have hzm : (d i : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h3 : Deep p 1 (((c i * (1 - e i * d i) : ℤ)) : ℚ) := by
      apply deep_dvd
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [he, inv_mul_cancel₀ hzm]
      ring
    have h4 : Deep p 0 (1/(d i : ℚ)) := by
      right
      rw [padicValRat.div one_ne_zero hdq, padicValRat.one, padicValRat.of_int,
        padicValInt.eq_zero_of_not_dvd hdi]
      simp
    have := h3.mul h4
    rw [add_zero] at this
    convert this using 1
    push_cast
    field_simp
  have := h2.add h1
  convert this using 1
  push_cast
  rw [Finset.sum_sub_distrib]
  ring

end Approx

section Odd
variable {p : ℕ} [hp : Fact p.Prime]

lemma dvd_reflect (hm : p % 4 = 3) {r m j t : ℕ} (hN : 4*m+3 = p^r) (hj : j ≤ m)
    (ht : t ≤ r) (h : p^t ∣ 4*j+1) : p^t ∣ 4*(2*m+1-j)+1 := by
  have h1 : p^t ∣ 2*(4*m+3) := hN ▸ (pow_dvd_pow p ht).mul_left 2
  have e : 4*(2*m+1-j)+1 = 2*(4*m+3) - (4*j+1) := by omega
  rw [e]
  exact Nat.dvd_sub h1 h

lemma odd_node_lt {r m j : ℕ} (hN : 4*m+3 = p^r) (hj : j ≤ m) :
    multiplicity p (4*j+1) ≤ r := by
  have h := val_lt_of_abs_lt (p := p) (r := r) (a := ((4*j+1 : ℕ) : ℤ))
    (by positivity) (by rw [Int.natAbs_natCast]; omega)
  rw [padicValInt.of_nat] at h
  omega

/-- Lemma 4: at an odd level every weight has valuation at least `r - 1`. -/
lemma weight_lower (hm : p % 4 = 3) {r m j : ℕ} (hN : 4*m+3 = p^r) (hj : j ≤ m) :
    Deep p ((r:ℤ)-1) (weight m j) := by
  apply (weight_near hm hN hj).deep
  have h1 := (KK_deep hm hN).mul (model_deep hm hN hj)
  have hK := cb_val_top hm m r hN
  have hd := pow_multiplicity_dvd p (4*j+1)
  have h2 := cb_val_node hm j _ hd
  have h3 := cb_val_node hm _ _ (dvd_reflect hm hN hj (odd_node_lt hN hj) hd)
  exact h1.mono (by omega)

/-- Lemma 4: nodes of valuation exactly one gain an extra power. -/
lemma weight_one (hm : p % 4 = 3) {r m j : ℕ} (hN : 4*m+3 = p^r) (hj : j ≤ m)
    (hd : p ∣ 4*j+1) (hd2 : ¬ p^2 ∣ 4*j+1) (hr : 1 ≤ r) : Deep p (r:ℤ) (weight m j) := by
  apply (weight_near hm hN hj).deep
  have h1 := (KK_deep hm hN).mul (model_deep hm hN hj)
  have hK := cb_val_top hm m r hN
  have hd' : p^1 ∣ 4*j+1 := by simpa using hd
  have h2 := cb_val_node hm j 1 hd'
  have h3 := cb_val_node hm _ 1 (dvd_reflect hm hN hj hr hd')
  have h4 := small_mult (p := p) hd2
  exact h1.mono (by omega)

/-- Lemma 5 in rational form: the model weights over unit nodes cancel modulo `p`. -/
lemma model_cancel (hm : p % 4 = 3) {r m : ℕ} (hN : 4*m+3 = p^r) (hr : 3 ≤ r) :
    Deep p 1 (∑ j ∈ (Finset.range (m+1)).filter (fun j => ¬ p ∣ 4*j+1), model m j) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    apply not_dvd_two (p := p) hm
    rw [← ZMod.natCast_eq_zero_iff]
    exact_mod_cast h
  have hNz : (4*(m:ZMod p)+3) = 0 := by
    have h : ((4*m+3 : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, hN]
      exact dvd_pow_self p (by omega)
    exact_mod_cast h
  -- the digit shape of `L = 2m+1`
  have hQodd : p^(r-2) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr (by omega)))
  have hL : 2*m+1 = ((p^(r-2)/2)*p+p/2)*p+p/2 := by
    have e1 : p^r = p^2 * p^(r-2) := by rw [← pow_add]; congr 1; omega
    have e2 : 2*(p^(r-2)/2)+1 = p^(r-2) := by omega
    have e3 : 2*(p/2)+1 = p := by omega
    generalize p^(r-2)/2 = Q at *
    generalize p/2 = H at *
    have e4 : 2*((Q*p+H)*p+H)+1 = p^r := by
      rw [e1, ← e2, ← e3]; ring
    omega
  have hs := half_sum (p := p) m h2 (conv_inv (p/2) (p^(r-2)/2) (by omega)
    (Nat.odd_iff.mpr (by omega)) (2*m+1) hL)
  have hdz : ∀ j : ℕ, (((2*m+1 : ℕ):ZMod p) - 2*j) = 0 ↔ p ∣ 4*j+1 := by
    intro j
    rw [← ZMod.natCast_eq_zero_iff]
    have e : ((4*j+1 : ℕ) : ZMod p) = (-2)*(((2*m+1 : ℕ):ZMod p) - 2*j) := by
      push_cast
      linear_combination hNz
    rw [e, mul_eq_zero]
    simp [h2]
  have ht : ∑ j ∈ (Finset.range (m+1)).filter (fun j => ¬ p ∣ 4*j+1),
      ((((-1)^j * (j.centralBinom:ℤ) * ((2*m+1-j).centralBinom:ℤ) : ℤ)) : ZMod p) *
        ((2*(m:ℤ)+1-2*j : ℤ) : ZMod p)⁻¹ = 0 := by
    rw [← hs, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : p ∣ 4*j+1
    · rw [ite_eq_right (not_not.mpr h), (hdz j).mpr h, inv_zero, mul_zero]
    · rw [ite_eq_left h]
      push_cast
      rfl
  have h := deep_of_zmod _ _ _ (by
    intro j hj hd
    apply (Finset.mem_filter.mp hj).2
    rw [← hdz j]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    push_cast at hd ⊢
    exact hd) ht
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  unfold model
  push_cast
  rfl

/-- Lemma 5: the weights at unit nodes sum to zero modulo `p^r`. -/
lemma unit_cancel (hm : p % 4 = 3) {r m : ℕ} (hN : 4*m+3 = p^r) (hr : 3 ≤ r) :
    Deep p (r:ℤ) (∑ j ∈ (Finset.range (m+1)).filter (fun j => ¬ p ∣ 4*j+1), weight m j) := by
  have hK : Deep p ((r:ℤ)-1) (KK m) := by
    have := cb_val_top hm m r hN
    exact (KK_deep hm hN).mono (by omega)
  have hdiff : Deep p (r:ℤ) (∑ j ∈ (Finset.range (m+1)).filter (fun j => ¬ p ∣ 4*j+1),
      (weight m j - KK m * model m j)) := by
    apply Deep.sum
    intro j hj
    obtain ⟨hj, hd⟩ := Finset.mem_filter.mp hj
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨e, he, hw⟩ := weight_near hm hN hj
    rw [hw, show KK m * model m j * e - KK m * model m j = (KK m * model m j) * (e-1) by ring]
    have hmo := model_deep hm hN hj
    rw [multiplicity_eq_zero_of_not_dvd hd] at hmo
    have := (hK.mul hmo).mul he
    exact this.mono (by omega)
  have hmain := hK.mul (model_cancel hm hN hr)
  rw [sub_add_cancel] at hmain
  have := hdiff.add hmain
  rw [Finset.sum_sub_distrib, Finset.mul_sum, sub_add_cancel] at this
  exact this

/-- The first family of Lemma 6 at an odd level. -/
lemma odd_first_sum (hm : p % 4 = 3) {r m : ℕ} (hN : 4*m+3 = p^r) (hr : 3 ≤ r) :
    Deep p (r:ℤ) (∑ j ∈ (Finset.range (m+1)).filter (fun j => ¬ p^2 ∣ 4*j+1),
      weight m j) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => p ∣ 4*j+1)]
  apply Deep.add
  · apply Deep.sum
    intro j hj
    obtain ⟨hj, hd⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj, hd2⟩ := Finset.mem_filter.mp hj
    exact weight_one hm hN (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hd hd2 (by omega)
  · rw [Finset.filter_filter]
    have e : (Finset.range (m+1)).filter (fun j => ¬ p^2 ∣ 4*j+1 ∧ ¬ p ∣ 4*j+1) =
        (Finset.range (m+1)).filter (fun j => ¬ p ∣ 4*j+1) := by
      apply Finset.filter_congr
      intro j _
      exact ⟨fun h => h.2, fun h => ⟨fun h' => h ((dvd_pow_self p two_ne_zero).trans h'), h⟩⟩
    rw [e]
    exact unit_cancel hm hN hr

end Odd

/-- Swisher (F.3), cases 2 and 3. The equality branch handles valuation at zero. -/
theorem main_theorem (p r : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hr : 2 ≤ r) :
    D p r = 0 ∨ (exponent r : ℤ) ≤ padicValRat p (D p r) := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hev : Even r
  · exact even_case p r hmod hr hev
  · have hN := odd_level hmod hev
    have hr3 : 3 ≤ r := by
      rcases Nat.lt_or_ge 2 r with h | h
      · exact h
      · exact absurd (show Even r by rw [show r = 2 by omega]; exact even_two) hev
    exact odd_case p r hmod hr hev (odd_first_sum hmod hN hr3) (fun j hj =>
      weight_lower hmod hN ((lift_bound p r j hmod hr).mpr
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))

lemma hypotheses_realized :
    ∃ p r : ℕ, p.Prime ∧ p % 4 = 3 ∧ 2 ≤ r := by
  exact ⟨3, 2, by decide⟩

lemma S_zero : S 0 = 1 := by simp [S]

lemma even_example : exponent 2 = 4 ∧ padicValRat 3 (D 3 2) = 7 := by
  constructor
  · decide
  · norm_num [D, S, Finset.sum_range_succ, ascPochhammer_succ_eval, Nat.factorial]
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [padicValRat.div (by norm_num) (by norm_num)]
    change padicValRat 3 ((264627 : ℕ) : ℚ) - padicValRat 3 ((32768 : ℕ) : ℚ) = 7
    rw [padicValRat.of_nat, padicValRat.of_nat]
    have hn : multiplicity 3 (264627 : ℕ) = 7 :=
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    have hd : multiplicity 3 (32768 : ℕ) = 0 :=
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    rw [hn, hd]
    norm_num

lemma odd_example : exponent 3 = 3 ∧ padicValRat 3 (D 3 3) = 3 := by
  constructor
  · decide
  · norm_num [D, S, Finset.sum_range_succ, ascPochhammer_succ_eval, Nat.factorial]
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [padicValRat.div (by norm_num) (by norm_num)]
    change padicValRat 3 ((2277654863808879 : ℕ) : ℚ) - padicValRat 3 ((281474976710656 : ℕ) : ℚ) = 3
    rw [padicValRat.of_nat, padicValRat.of_nat]
    have hn : multiplicity 3 (2277654863808879 : ℕ) = 3 :=
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    have hd : multiplicity 3 (281474976710656 : ℕ) = 0 :=
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    rw [hn, hd]
    norm_num

end P070
