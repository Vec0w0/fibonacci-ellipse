import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# A Fibonacci threshold for triangles among elliptic focal distances
Problem and attaining construction: Nilotpal Kanti Sinha
https://math.stackexchange.com/questions/5153255
https://math.stackexchange.com/a/5153340
Independent proof of the lower bound and machine verification, 2026-12-26.

Read the last section for the original question, the quantitative strengthening
and both sharp thresholds. The theorem 'original_question' includes n = 2.
K uses all triples of positions from the unsorted list of Euclidean distances.
The ellipse has semimajor axis one. Common positive scaling preserves all
strict triangle inequalities. No numerical testing is used by this file.
-/

/-!
We use zero-based indices. 'acc n f' sums the values at 0,...,n-1.
The count is over labelled lengths, so equal numbers retain their multiplicity.
All conditions in the actual triangle test are strict.
-/
noncomputable section
namespace Ellipse
set_option autoImplicit false
set_option maxHeartbeats 800000

def acc : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => acc n f + f n

def hit (a b : ℝ) : ℤ := if a < b then 1 else 0

def tri (a b c : ℝ) : ℤ :=
  if a < b+c ∧ b < a+c ∧ c < a+b then 1 else 0

-- For two distinct points there are four choices of three labels.
def two (s a b : ℝ) : ℤ :=
  tri a (s-a) b + tri a (s-a) (s-b) + tri a b (s-b) + tri (s-a) b (s-b)

-- For three distinct points, one label is chosen at each point.
def three (s a b c : ℝ) : ℤ :=
  tri a b c + tri a b (s-c) + tri a (s-b) c + tri a (s-b) (s-c) +
  tri (s-a) b c + tri (s-a) b (s-c) + tri (s-a) (s-b) c + tri (s-a) (s-b) (s-c)

def count (s : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℤ :=
  acc n fun j => acc j fun i =>
    two s (x i) (x j) + acc i fun l => three s (x l) (x i) (x j)

def row (x : ℕ → ℝ) (j i : ℕ) : ℤ :=
  hit (x j) (2*x i) + 3 * acc i (fun l => hit (x j) (x l+x i))

def rim (s : ℝ) (x : ℕ → ℝ) (j i : ℕ) : ℤ :=
  hit s (x i+2*x j) + hit s (2*x i+x j) + 3 * acc i (fun l => hit s (x l+x i+x j))

def cost (x : ℕ → ℝ) (n : ℕ) := acc n (fun j => acc j (row x j))
def border (s : ℝ) (x : ℕ → ℝ) (n : ℕ) := acc n (fun j => acc j (rim s x j))

def baseline (n : ℕ) : ℤ := (n.choose 2 : ℤ) + 2 * (n.choose 3 : ℤ)

def F (i : ℕ) : ℝ := Nat.fib i
def clip (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | k+1 => min (x (k+1)) (2 * clip x k)

def flag (a b : ℝ) : ℤ := hit (2*b) (3*a)
def rate : ℝ := 8/7

variable {x : ℕ → ℝ} {s : ℝ} {j i n : ℕ}

lemma hit0 {a b : ℝ} (h : b ≤ a) : hit a b = 0 := if_neg (not_lt.mpr h)
lemma hit1 {a b : ℝ} (h : a < b) : hit a b = 1 := if_pos h
lemma hitNN (a b : ℝ) : 0 ≤ hit a b := by unfold hit; split <;> decide
lemma flag01 (a b : ℝ) : 0 ≤ flag a b ∧ flag a b ≤ 1 := by
  unfold flag hit; split <;> decide

lemma accNN {f : ℕ → ℤ} (h : ∀ k, 0 ≤ f k) (n : ℕ) : 0 ≤ acc n f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg ih (h n)

lemma accZero {f : ℕ → ℤ} (h : ∀ k < n, f k = 0) : acc n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [acc, ih (by intro k hk; exact h k (by omega)), h n (by omega), add_zero]

lemma rowNN (x : ℕ → ℝ) (j i : ℕ) : 0 ≤ row x j i :=
  add_nonneg (hitNN ..) (mul_nonneg (by decide) (accNN (fun _ => hitNN ..) i))

lemma rimNN (s : ℝ) (x : ℕ → ℝ) (j i : ℕ) : 0 ≤ rim s x j i :=
  add_nonneg (add_nonneg (hitNN ..) (hitNN ..)) (mul_nonneg (by decide)
    (accNN (fun _ => hitNN ..) i))

lemma rimLB (s : ℝ) (x : ℕ → ℝ) (j i : ℕ) :
    hit s (x i+2*x j) + hit s (2*x i+x j) ≤ rim s x j i :=
  le_add_of_nonneg_right (mul_nonneg (by decide) (accNN (fun _ => hitNN ..) i))

lemma costStep (x : ℕ → ℝ) (n : ℕ) : cost x (n+1) = cost x n + acc n (row x n) := rfl
lemma borderStep (s : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    border s x (n+1) = border s x n + acc n (rim s x n) := rfl

lemma Frec (n : ℕ) : F (n+2) = F n + F (n+1) := by
  simp only [F, Nat.fib_add_two, Nat.cast_add]
lemma Fmono : Monotone F := fun _ _ h => Nat.cast_le.mpr (Nat.fib_mono h)
lemma Fnn (n : ℕ) : 0 ≤ F n := Nat.cast_nonneg _
lemma Fone : F 1 = 1 := by simp [F]
lemma Ftwo : F 2 = 1 := by simp [F]
lemma Fthree : F 3 = 2 := by rw [Frec 1, Fone, Ftwo]; norm_num
lemma Fpos {m : ℕ} (hm : 1 ≤ m) : 0 < F m := lt_of_lt_of_le (by rw [Fone]; norm_num) (Fmono hm)
lemma Fbounds (m : ℕ) : F (m+3) ≤ 2 * F (m+2) ∧ 3 * F (m+2) ≤ 2 * F (m+3) := by
  have e := Frec (m+1)
  have d := Frec m
  have h := Fmono (Nat.le_succ m)
  have i := Fmono (Nat.le_succ (m+1))
  constructor <;> linarith

lemma clipLe (x : ℕ → ℝ) (i : ℕ) : clip x i ≤ x i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact min_le_left _ _
lemma clipUp (x : ℕ → ℝ) (i : ℕ) : clip x (i+1) ≤ 2 * clip x i := min_le_right _ _
lemma clipLo (hm : Monotone x) (hp : 0 < x 0) (i : ℕ) :
    x 0 ≤ clip x i ∧ clip x i ≤ clip x (i+1) := by
  have lo : x 0 ≤ clip x i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact le_min (hm (Nat.zero_le _)) (by linarith)
  exact ⟨lo, le_min ((clipLe x i).trans (hm (Nat.le_succ _))) (by linarith)⟩

lemma ratePos : 0 < rate := by norm_num [rate]
lemma raise {a b : ℤ} (h : a ≤ b) : rate ^ a ≤ rate ^ b :=
  zpow_le_zpow_right₀ (by norm_num [rate]) h

end Ellipse
end

noncomputable section
namespace Ellipse
set_option autoImplicit false
set_option maxHeartbeats 1000000

private lemma triHit {a b c u v : ℝ}
    (h : (a < b+c ∧ b < a+c ∧ c < a+b) ↔ u < v) : tri a b c = hit u v := by
  unfold tri hit
  simp only [h]

private lemma triOne {a b c : ℝ} (h : a < b+c ∧ b < a+c ∧ c < a+b) :
    tri a b c = 1 := if_pos h

private lemma twoEq {a b s : ℝ} (p : 0 < a) (ab : a ≤ b) (bs : 2*b ≤ s) :
    two s a b = 1 + hit b (2*a) + (hit s (a+2*b) + hit s (2*a+b)) := by
  have e1 : tri a (s-a) b = hit s (2*a+b) := by
    apply triHit; constructor <;> intro h <;> [obtain ⟨_,h,_⟩ := h; skip] <;> (repeat' apply And.intro) <;> linarith
  have e2 : tri a (s-a) (s-b) = hit b (2*a) := by
    apply triHit; constructor <;> intro h <;> [obtain ⟨_,h,_⟩ := h; skip] <;> (repeat' apply And.intro) <;> linarith
  have e3 : tri a b (s-b) = hit s (a+2*b) := by
    apply triHit; constructor <;> intro h <;> [obtain ⟨_,_,h⟩ := h; skip] <;> (repeat' apply And.intro) <;> linarith
  have e4 : tri (s-a) b (s-b) = 1 := by apply triOne; (repeat' apply And.intro) <;> linarith
  unfold two
  rw [e1,e2,e3,e4]; ring

private lemma threeEq {a b c s : ℝ} (p : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cs : 2*c ≤ s) :
    three s a b c = 2 + 3 * hit c (a+b) + 3 * hit s (a+b+c) := by
  have e1 : tri a b c = hit c (a+b) := by
    apply triHit; constructor <;> intro h <;> [obtain ⟨_,_,h⟩ := h; skip] <;> (repeat' apply And.intro) <;> linarith
  have e2 : tri a b (s-c) = hit s (a+b+c) := by
    apply triHit; constructor <;> intro h <;> [obtain ⟨_,_,h⟩ := h; skip] <;> (repeat' apply And.intro) <;> linarith
  have e3 : tri a (s-b) c = hit s (a+b+c) := by
    apply triHit; constructor <;> intro h <;> [obtain ⟨_,h,_⟩ := h; skip] <;> (repeat' apply And.intro) <;> linarith
  have e4 : tri a (s-b) (s-c) = hit c (a+b) := by
    apply triHit; constructor <;> intro h <;> [obtain ⟨_,h,_⟩ := h; skip] <;> (repeat' apply And.intro) <;> linarith
  have e5 : tri (s-a) b c = hit s (a+b+c) := by
    apply triHit; constructor <;> intro h <;> [obtain ⟨h,_,_⟩ := h; skip] <;> (repeat' apply And.intro) <;> linarith
  have e6 : tri (s-a) b (s-c) = hit c (a+b) := by
    apply triHit; constructor <;> intro h <;> [obtain ⟨h,_,_⟩ := h; skip] <;> (repeat' apply And.intro) <;> linarith
  have e7 : tri (s-a) (s-b) c = 1 := by apply triOne; (repeat' apply And.intro) <;> linarith
  have e8 : tri (s-a) (s-b) (s-c) = 1 := by apply triOne; (repeat' apply And.intro) <;> linarith
  unfold three
  rw [e1,e2,e3,e4,e5,e6,e7,e8]; ring

variable {x : ℕ → ℝ} {s : ℝ} {j i n : ℕ}

private lemma sumThree (hm : Monotone x) (hp : 0 < x 0) (ij : i ≤ j)
    (hs : 2*x j ≤ s) (m : ℕ) (mi : m ≤ i) :
    (acc m fun l => three s (x l) (x i) (x j)) =
    2 * (m : ℤ) + 3 * acc m (fun l => hit (x j) (x l+x i)) +
      3 * acc m (fun l => hit s (x l+x i+x j)) := by
  induction m with
  | zero => simp [acc]
  | succ m ih =>
    simp only [acc, ih (by omega), threeEq (hp.trans_le (hm (Nat.zero_le m)))
      (hm (by omega : m ≤ i)) (hm ij) hs, Nat.cast_succ]
    ring

private lemma sumRow (hm : Monotone x) (hp : 0 < x 0) (hs : 2*x j ≤ s)
    (m : ℕ) (mj : m ≤ j) :
    (acc m fun i => two s (x i) (x j) + acc i fun l => three s (x l) (x i) (x j)) =
    (m : ℤ) + 2 * (m.choose 2 : ℤ) + acc m (row x j) + acc m (rim s x j) := by
  induction m with
  | zero => simp [acc]
  | succ m ih =>
    have ij : m ≤ j := by omega
    simp only [acc, ih ij, twoEq (hp.trans_le (hm (Nat.zero_le m))) (hm ij) hs,
      sumThree hm hp ij hs m le_rfl, Nat.choose_succ_succ m 1, Nat.choose_one_right,
      Nat.cast_succ, Nat.cast_add]
    unfold row rim
    ring

theorem count_eq (hm : Monotone x) (hp : 0 < x 0) (hs : ∀ i < n, 2*x i ≤ s) :
    count s x n = baseline n + cost x n + border s x n := by
  induction n with
  | zero => simp [count, baseline, cost, border, acc]
  | succ n ih =>
    have h := ih (by intro i hi; exact hs i (by omega))
    unfold count at h ⊢
    rw [acc, h, sumRow hm hp (hs n (by omega)) n le_rfl, costStep, borderStep]
    unfold baseline
    simp only [Nat.choose_succ_succ n 1, Nat.choose_succ_succ n 2, Nat.choose_one_right, Nat.cast_add]
    ring

private lemma choose2 (n : ℕ) : ((2*n).choose 2 : ℤ) = n + 4*(n.choose 2 : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [Nat.choose_succ_succ _ 1, Nat.choose_one_right, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ih]
    ring

theorem four_baseline (n : ℕ) : 4 * baseline n = ((2*n).choose 3 : ℤ) := by
  induction n with
  | zero => simp [baseline]
  | succ n ih =>
    unfold baseline at *
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [Nat.choose_succ_succ _ 2, Nat.choose_succ_succ _ 1,
      Nat.choose_one_right, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith [choose2 n]

end Ellipse
end

noncomputable section
namespace Ellipse
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {x : ℕ → ℝ} {k : ℕ}

private lemma addLast (n : ℕ) (f : ℕ → ℤ) : acc (n+1) f = acc n f + f n := rfl

-- Lower bounds on the number of extra triangles involving the new point.
private lemma cost1 (h : x (k+2) < 2*x (k+1)) : 1 ≤ acc (k+2) (row x (k+2)) := by
  rw [acc]
  have h0 := accNN (rowNN x (k+2)) (k+1)
  change 1 ≤ acc (k+1) _ + (hit _ _ + 3 * acc (k+1) _)
  rw [hit1 h]
  have h1 := accNN (fun l => hitNN (x (k+2)) (x l + x (k+1))) (k+1)
  omega

private lemma cost4 (hm : Monotone x) (h : x (k+2) < x k + x (k+1)) :
    4 ≤ acc (k+2) (row x (k+2)) := by
  have h0 := accNN (rowNN x (k+2)) (k+1)
  have h1 := accNN (fun l => hitNN (x (k+2)) (x l + x (k+1))) k
  have h2 : x (k+2) < 2 * x (k+1) := by linarith [hm (Nat.le_succ k)]
  rw [acc]
  change 4 ≤ acc (k+1) _ + (hit _ _ + 3 * acc (k+1) _)
  rw [hit1 h2, addLast k (fun l => hit (x (k+2)) (x l + x (k+1))), hit1 h]
  omega

private lemma cost7 (hm : Monotone x) (h : x (k+3) < x k + x (k+2)) :
    7 ≤ acc (k+3) (row x (k+3)) := by
  have h0 := accNN (rowNN x (k+3)) (k+2)
  have h1 := accNN (fun l => hitNN (x (k+3)) (x l + x (k+2))) k
  have h2 : x (k+3) < 2 * x (k+2) := by linarith [hm (by omega : k ≤ k+2)]
  have h3 : x (k+3) < x (k+1) + x (k+2) := by linarith [hm (Nat.le_succ k)]
  rw [acc]
  change 7 ≤ acc (k+2) _ + (hit _ _ + 3 * acc (k+2) _)
  rw [hit1 h2, addLast (k+1) (fun l => hit (x (k+3)) (x l + x (k+2))),
      addLast k (fun l => hit (x (k+3)) (x l + x (k+2))), hit1 h3, hit1 h]
  omega

-- Estimates written without division by a length or Fibonacci weight.
private lemma weighted {A B u v w : ℝ} {e : ℤ}
    (a : 0 ≤ A) (b : 0 ≤ B) (ab : A ≤ 2*B) (ba : 3*B ≤ 2*A)
    (p : 0 ≤ v) (uv : u ≤ v) (vw : v ≤ w)
    (cases' :
       (w = 2*v ∧ e ≤ 1 - flag u v) ∨
       (u+v ≤ w ∧ e ≤ 0) ∨
       (u+2*v ≤ 2*w ∧ e ≤ -2) ∨
       e ≤ -5) :
    ((A+B)*v+A*u) * rate^e ≤ A*w+B*v := by
  have au := mul_le_mul_of_nonneg_left uv a
  have av := mul_nonneg a p
  have bv := mul_nonneg b p
  have dv := mul_le_mul_of_nonneg_right ab p
  have aw := mul_le_mul_of_nonneg_left vw a
  have w0 : 0 ≤ A*w+B*v := by linarith
  by_cases hp : (A+B)*v+A*u < 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hp.le (zpow_nonneg ratePos.le e)).trans w0
  have h := le_of_not_gt hp
  rcases cases' with ⟨hw,he⟩ | ⟨hw,he⟩ | ⟨hw,he⟩ | he
  · by_cases f : 2*v < 3*u
    · rw [flag, hit1 f] at he
      refine (mul_le_mul_of_nonneg_left (raise (show e ≤ 0 by omega)) h).trans ?_
      rw [hw, zpow_zero]; linarith
    · refine (mul_le_mul_of_nonneg_left (raise (show e ≤ 1 by have := flag01 u v; omega)) h).trans ?_
      rw [hw, zpow_one, rate]
      linarith [mul_le_mul_of_nonneg_right ba p, mul_le_mul_of_nonneg_left (le_of_not_gt f) a]
  · refine (mul_le_mul_of_nonneg_left (raise he) h).trans ?_
    rw [zpow_zero]; linarith [mul_le_mul_of_nonneg_left hw a]
  · have bound : rate ^ (-2 : ℤ) ≤ 4/5 := by norm_num [rate]
    refine (mul_le_mul_of_nonneg_left ((raise he).trans bound) h).trans ?_
    linarith [mul_le_mul_of_nonneg_left hw a]
  · have bound : rate ^ (-5 : ℤ) ≤ 3/5 := by norm_num [rate]
    refine (mul_le_mul_of_nonneg_left ((raise he).trans bound) h).trans ?_
    linarith

private lemma stepBound (hm : Monotone x) (hp : 0 < x 0)
    (ok : k = 0 → x k + x (k+1) ≤ x (k+2)) (m : ℕ) :
    ((F (m+3)+F (m+2))*clip x (k+1) + F (m+3)*clip x k) *
      rate ^ (1 - acc (k+2) (row x (k+2)) + flag (clip x (k+1)) (clip x (k+2))
                - flag (clip x k) (clip x (k+1))) ≤
    F (m+3)*clip x (k+2) + F (m+2)*clip x (k+1) := by
  have uv := (clipLo hm hp k).2
  have vw := (clipLo hm hp (k+1)).2
  have p := hp.trans_le (clipLo hm hp (k+1)).1
  have next := flag01 (clip x (k+1)) (clip x (k+2))
  have prev := flag01 (clip x k) (clip x (k+1))
  have hc := clipLe x (k+1)
  apply weighted (Fnn _) (Fnn _) (Fbounds m).1 (Fbounds m).2 p.le uv vw
  by_cases h : 2*x (k+1) ≤ x (k+2)
  · have hw : clip x (k+2) = 2*clip x (k+1) := min_eq_right (by linarith)
    have f : flag (clip x (k+1)) (clip x (k+2)) = 0 := hit0 (by linarith)
    have := accNN (rowNN x (k+2)) (k+2)
    exact Or.inl ⟨hw, by omega⟩
  have step := cost1 (lt_of_not_ge h)
  right
  by_cases g : x k + x (k+1) ≤ x (k+2)
  · have gu : clip x k + clip x (k+1) ≤ clip x (k+2) :=
      le_min (by linarith [clipLe x k]) (by linarith)
    have f : flag (clip x (k+1)) (clip x (k+2)) = 0 := hit0 (by linarith [clipUp x k])
    exact Or.inl ⟨gu, by omega⟩
  right
  have ge := cost4 hm (lt_of_not_ge g)
  cases k with
  | zero => exact (g (ok rfl)).elim
  | succ k =>
    by_cases u : x k + x (k+2) ≤ x (k+3)
    · have lo : clip x (k+1) + 2*clip x (k+2) ≤ 2*clip x (k+3) := by
        have l : clip x k + clip x (k+2) ≤ clip x (k+3) :=
          le_min (by linarith [clipLe x k]) (by linarith [(clipLo hm hp k).2])
        linarith [clipUp x k]
      exact Or.inl ⟨lo, by omega⟩
    · have : 7 ≤ acc (k+1+2) (row x (k+1+2)) := cost7 hm (lt_of_not_ge u)
      exact Or.inr (by omega)

-- The initial step with three points needs its own estimate; no predecessor
-- before the first point is assumed.
private lemma initial3 (hm : Monotone x) (hp : 0 < x 0)
    (bad : x 2 < x 0 + x 1) (m : ℕ) :
    F (m+5) * x 0 * rate ^ ((1:ℤ) - cost x 3 + flag (clip x 1) (clip x 2)) ≤
      F (m+3)*clip x 2 + F (m+2)*clip x 1 := by
  have hh : F (m+5) = 2*F (m+3)+F (m+2) := by linarith [Frec (m+3), Frec (m+2)]
  have ff := flag01 (clip x 1) (clip x 2)
  have f := mul_nonneg (Fnn (m+5)) hp.le
  have l := (clipLo hm hp 1).1
  have wb := mul_le_mul_of_nonneg_left l (Fnn (m+2))
  have hw := (clipLo hm hp 2).1
  by_cases h : 2*x 0 ≤ x 2
  · have ww : 2*x 0 ≤ clip x 2 := le_min h (by linarith)
    have wA := mul_le_mul_of_nonneg_left ww (Fnn (m+3))
    have c : 4 ≤ cost x 3 := by
      rw [costStep]
      exact le_add_of_nonneg_of_le (accNN (fun j => accNN (rowNN x j) j) 2)
        (cost4 (k := 0) hm bad)
    refine (mul_le_mul_of_nonneg_left (raise (show (1:ℤ) - cost x 3 +
      flag (clip x 1) (clip x 2) ≤ 0 by omega)) f).trans ?_
    rw [zpow_zero, hh]; linarith
  · have small := lt_of_not_ge h
    have s1 : x 1 < 2*x 0 := (hm (by decide : 1 ≤ 2)).trans_lt small
    have s2 : x 2 < 2*x 1 := by linarith [hm (by decide : 0 ≤ 1)]
    have c : cost x 3 = 6 := by
      simp only [cost, acc, row, hit1 s1, hit1 small, hit1 s2, hit1 bad]
      norm_num
    have r : rate ^ ((1:ℤ) - cost x 3 + flag (clip x 1) (clip x 2)) ≤ 3/5 :=
      (raise (show (1:ℤ) - cost x 3 + flag (clip x 1) (clip x 2) ≤ -4 by omega)).trans
        (by norm_num [rate])
    refine (mul_le_mul_of_nonneg_left r f).trans ?_
    rw [hh]
    linarith [mul_le_mul_of_nonneg_right (Fbounds m).1 hp.le,
      mul_le_mul_of_nonneg_left hw (Fnn (m+3))]

-- k+2 is the current prefix length and m is the number of remaining points.
theorem potential (hm : Monotone x) (hp : 0 < x 0) (k m : ℕ) :
    F (m+k+4) * x 0 * rate ^ ((k:ℤ) - cost x (k+2) + flag (clip x k) (clip x (k+1))) ≤
      F (m+3)*clip x (k+1) + F (m+2)*clip x k := by
  induction k generalizing m with
  | zero =>
    have h1 := (clipLo hm hp 1).1
    have c : cost x 2 = hit (x 1) (2*x 0) := by simp [cost, acc, row]
    have t : (0:ℤ) - cost x 2 + flag (clip x 0) (clip x 1) ≤ 0 := by
      rw [c]
      by_cases h : x 1 < 2*x 0
      · rw [hit1 h]
        have := flag01 (clip x 0) (clip x 1)
        omega
      · have e : clip x 1 = 2*x 0 := min_eq_right (le_of_not_gt h)
        rw [hit0 (le_of_not_gt h), e, flag, show clip x 0 = x 0 from rfl, hit0 (by linarith)]
        omega
    simp only [Nat.cast_zero, Nat.zero_add, Nat.add_zero]
    refine (mul_le_mul_of_nonneg_left (raise t) (mul_nonneg (Fnn (m+4)) hp.le)).trans ?_
    rw [zpow_zero, show clip x 0 = x 0 from rfl, Frec (m+2)]
    linarith [mul_le_mul_of_nonneg_left h1 (Fnn (m+3))]
  | succ k ih =>
    by_cases ok : k = 0 → x k + x (k+1) ≤ x (k+2)
    · have old := ih (m+1)
      rw [show m+1+k+4 = m+(k+1)+4 by omega, show m+1+3 = m+2+2 by omega,
          Frec (m+2), show m+1+2 = m+3 by omega, add_comm (F (m+2))] at old
      have step := stepBound hm hp ok m
      let d : ℤ := 1 - acc (k+2) (row x (k+2)) + flag (clip x (k+1)) (clip x (k+2))
                  - flag (clip x k) (clip x (k+1))
      have chain := (mul_le_mul_of_nonneg_right old (zpow_nonneg ratePos.le d)).trans step
      rw [mul_assoc (F _ * x 0), ← zpow_add₀ ratePos.ne'] at chain
      have ee : (k:ℤ) - cost x (k+2) + flag (clip x k) (clip x (k+1)) + d =
          ((k+1:ℕ):ℤ) - cost x (k+3) + flag (clip x (k+1)) (clip x (k+2)) := by
        unfold d
        rw [costStep x (k+2), Nat.cast_succ]; ring
      rw [ee] at chain
      exact chain
    · have hk : k = 0 := by by_contra q; exact ok (fun h => (q h).elim)
      subst k
      have bad : x 2 < x 0 + x 1 := lt_of_not_ge (fun h => ok (fun _ => h))
      simpa only [Nat.cast_one] using initial3 hm hp bad m

end Ellipse
end

noncomputable section
namespace Ellipse
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {x : ℕ → ℝ} {k n : ℕ} {s : ℝ}

private lemma endNumeric {u v : ℝ} {b : ℤ}
    (p : 0 < u) (hu : u ≤ v) (hs : 2*v ≤ s)
    (b0 : 0 ≤ b)
    (b1 : s < 2*v+u → 1 ≤ b)
    (b2 : s < 2*v+u/2 → 2 ≤ b)
    (b3 : s < 2*v+u/2 → s < v+2*u → 3 ≤ b) :
    (2*v+u) * rate ^ (-b - flag u v) ≤ s := by
  have pos : 0 ≤ 2*v+u := by linarith
  have ft := flag01 u v
  by_cases h : s < 2*v+u
  · have b' := b1 h
    by_cases l : s < 2*v+u/2
    · have b'' := b2 l
      by_cases m : s < v+2*u
      · have b''' := b3 l m
        by_cases t : 2*v < 3*u
        · have he : -b - flag u v ≤ -4 := by rw [flag, hit1 t]; omega
          refine (mul_le_mul_of_nonneg_left (raise he) pos).trans ?_
          norm_num [rate]; linarith
        · have he : -b - flag u v ≤ -3 := by omega
          refine (mul_le_mul_of_nonneg_left (raise he) pos).trans ?_
          norm_num [rate]; linarith
      · have he : -b - flag u v ≤ -2 := by omega
        refine (mul_le_mul_of_nonneg_left (raise he) pos).trans ?_
        norm_num [rate]; linarith
    · by_cases t : 2*v < 3*u
      · have he : -b - flag u v ≤ -2 := by rw [flag, hit1 t]; omega
        refine (mul_le_mul_of_nonneg_left (raise he) pos).trans ?_
        norm_num [rate]; linarith
      · have he : -b - flag u v ≤ -1 := by omega
        refine (mul_le_mul_of_nonneg_left (raise he) pos).trans ?_
        norm_num [rate]; linarith
  · have he : -b - flag u v ≤ 0 := by omega
    refine (mul_le_mul_of_nonneg_left (raise he) pos).trans ?_
    rw [zpow_zero, mul_one]; exact le_of_not_gt h

lemma endBound (hm : Monotone x) (hp : 0 < x 0) (hs : 2*x (k+2) ≤ s) :
    (2*clip x (k+2)+clip x (k+1)) *
      rate ^ (-border s x (k+3) - flag (clip x (k+1)) (clip x (k+2))) ≤ s := by
  have hp' := hp.trans_le (clipLo hm hp (k+1)).1
  have uv := (clipLo hm hp (k+1)).2
  have h0 : 0 ≤ border s x (k+2) := accNN (fun j => accNN (rimNN s x j) j) _
  have h1 := accNN (rimNN s x (k+2)) k
  have h2 := rimLB s x (k+2) k
  have h3 := rimLB s x (k+2) (k+1)
  have e : border s x (k+3) = border s x (k+2) + (acc k (rim s x (k+2)) +
      rim s x (k+2) k + rim s x (k+2) (k+1)) := rfl
  have h4 := hitNN s (x k+2*x (k+2))
  have h5 := hitNN s (2*x k+x (k+2))
  have h6 := hitNN s (x (k+1)+2*x (k+2))
  have h7 := hitNN s (2*x (k+1)+x (k+2))
  have hA := clipLe x k
  have hB := clipLe x (k+1)
  have hC := clipLe x (k+2)
  have hD := clipUp x k
  apply endNumeric hp' uv (by linarith)
  · omega
  · intro hh
    have l1 : hit s (x (k+1)+2*x (k+2)) = 1 := hit1 (by linarith)
    omega
  · intro hh
    have l1 : hit s (x (k+1)+2*x (k+2)) = 1 := hit1 (by linarith)
    have l2 : hit s (x k+2*x (k+2)) = 1 := hit1 (by linarith)
    omega
  · intro hh gg
    have l1 : hit s (x (k+1)+2*x (k+2)) = 1 := hit1 (by linarith)
    have l2 : hit s (x k+2*x (k+2)) = 1 := hit1 (by linarith)
    have l3 : hit s (2*x (k+1)+x (k+2)) = 1 := hit1 (by linarith)
    omega

/-- The quantitative bound holds for arbitrary positive sorted short lengths
and their complements, not just those arising from distinct ellipse points. -/
theorem quantitative (hn : 3 ≤ n) (hm : Monotone x) (hp : 0 < x 0)
    (hs : ∀ i < n, 2*x i ≤ s) :
    F (n+2) * x 0 * rate ^ ((n:ℤ) - 2 - (count s x n - baseline n)) ≤ s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  have old := potential hm hp (k+1) 0
  rw [Nat.zero_add, Fthree, Ftwo, one_mul] at old
  have e := endBound hm hp (hs (k+2) (by omega))
  have c := (mul_le_mul_of_nonneg_right old
    (zpow_nonneg ratePos.le (-border s x (k+3) - flag (clip x (k+1)) (clip x (k+2))))).trans e
  rw [mul_assoc (F _ * x 0), ← zpow_add₀ ratePos.ne'] at c
  rw [count_eq hm hp hs]
  convert c using 3
  all_goals (push_cast; ring)

/-- Sharp necessary bound, with the count written using ordinary binomials. -/
theorem necessary (hn : 3 ≤ n) (hm : Monotone x) (hp : 0 < x 0)
    (hs : ∀ i < n, 2*x i ≤ s)
    (hc : 4 * count s x n ≤ ((2*n).choose 3 : ℤ) + 4 * ((n:ℤ)-2)) :
    F (n+2) * x 0 ≤ s := by
  have e : (0:ℤ) ≤ (n:ℤ) - 2 - (count s x n - baseline n) := by
    have := four_baseline n
    omega
  have hr := raise e
  rw [zpow_zero] at hr
  exact (le_mul_of_one_le_right (mul_nonneg (Fnn _) hp.le) hr).trans (quantitative hn hm hp hs)

end Ellipse
end

noncomputable section
namespace Ellipse
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {x : ℕ → ℝ} {s a : ℝ} {k n : ℕ}

def fibSeq (a : ℝ) (i : ℕ) := a * F (i+1)

lemma seqMono (ha : 0 < a) : Monotone (fibSeq a) := by
  intro i j h
  exact mul_le_mul_of_nonneg_left (Fmono (Nat.add_le_add_right h 1)) ha.le

lemma seqFirst (a : ℝ) : fibSeq a 0 = a := by simp [fibSeq, Fone]

lemma seqRec (a : ℝ) (k : ℕ) :
    fibSeq a (k+2) = fibSeq a k + fibSeq a (k+1) := by
  unfold fibSeq; rw [Frec (k+1), mul_add]

lemma seqStrict (ha : 0 < a) (k : ℕ) : fibSeq a (k+1) < fibSeq a (k+2) := by
  rw [seqRec]
  exact lt_add_of_pos_left _ (mul_pos ha (Fpos (by omega)))

lemma lastSum (a : ℝ) (k : ℕ) : 2*fibSeq a (k+1) + fibSeq a k = a * F (k+4) := by
  change _ = fibSeq a (k+3)
  rw [seqRec a (k+1), seqRec a k]; ring

private lemma seqCostStep (ha : 0 < a) (k : ℕ) :
    acc (k+3) (row (fibSeq a) (k+3)) = 1 := by
  let x := fibSeq a
  have hm : Monotone x := seqMono ha
  have eq : x (k+3) = x (k+1) + x (k+2) := seqRec a (k+1)
  have tri0 (i : ℕ) (hi : i ≤ k+2) :
      acc i (fun l => hit (x (k+3)) (x l + x i)) = 0 := by
    apply accZero
    intro l hl
    apply hit0
    rw [eq]; exact add_le_add (hm (by omega)) (hm hi)
  have old : acc (k+2) (row x (k+3)) = 0 := by
    apply accZero
    intro i hi
    have hit' : hit (x (k+3)) (2*x i) = 0 := by
      apply hit0
      linarith [hm (by omega : i ≤ k+1), hm (by omega : i ≤ k+2)]
    unfold row
    rw [hit', tri0 i (by omega)]; norm_num
  have last : hit (x (k+3)) (2*x (k+2)) = 1 := by
    apply hit1
    have lt : x (k+1) < x (k+2) := seqStrict ha k
    linarith
  change acc (k+3) (row x (k+3)) = _
  rw [acc, old]
  unfold row
  rw [last, tri0 _ le_rfl]; norm_num

lemma seqCost (ha : 0 < a) (k : ℕ) : cost (fibSeq a) (k+3) = (k:ℤ)+1 := by
  induction k with
  | zero =>
    have s0 : fibSeq a 0 = a := seqFirst _
    have s1 : fibSeq a 1 = a := by simp [fibSeq, Ftwo]
    have s2 : fibSeq a 2 = 2*a := by rw [seqRec a 0, s0, s1]; ring
    simp only [cost, acc, row, s0, s1, s2, hit1 (show a < 2*a by linarith),
      hit0 (le_refl (2*a)), hit0 (show a+a ≤ 2*a by linarith)]
    norm_num
  | succ k ih =>
    rw [show k.succ + 3 = (k+3)+1 by omega, costStep, ih, seqCostStep ha, Nat.cast_succ]

lemma noBorder (hm : Monotone x) (hs : 2*x (k+1)+x k ≤ s) : border s x (k+2) = 0 := by
  apply accZero
  intro j hj
  apply accZero
  intro i hi
  have a := hm (by omega : i ≤ k)
  have b := hm (by omega : j ≤ k+1)
  have c := hm (by omega : i ≤ j)
  have h0 : acc i (fun l => hit s (x l+x i+x j)) = 0 := by
    apply accZero
    intro l hl
    apply hit0
    linarith [hm (by omega : l ≤ j)]
  unfold rim
  rw [hit0 (show x i + 2*x j ≤ s by linarith), hit0 (show 2*x i + x j ≤ s by linarith), h0]
  norm_num

theorem achieves (hn : 3 ≤ n) (ha : 0 < a) (hs : a * F (n+2) ≤ s) :
    4 * count s (fibSeq a) n = ((2*n).choose 3 : ℤ) + 4*((n:ℤ)-2) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  have last : 2*fibSeq a (k+2) + fibSeq a (k+1) ≤ s := (lastSum a (k+1)).trans_le hs
  have hpos : 0 < fibSeq a 0 := by rw [seqFirst]; exact ha
  have hle : ∀ i < k+3, 2*fibSeq a i ≤ s := by
    intro i hi
    linarith [seqMono ha (by omega : i ≤ k+2), seqMono ha (Nat.zero_le (k+1))]
  rw [count_eq (seqMono ha) hpos hle, seqCost ha, noBorder (seqMono ha) last, ← four_baseline]
  push_cast; ring

theorem two_necessary (hm : Monotone x) (hp : 0 < x 0)
    (hs : ∀ i < 2, 2*x i ≤ s) (hc : count s x 2 ≤ 1) : 5*x 0 ≤ s := by
  rw [count_eq hm hp hs] at hc
  have base : baseline 2 = 1 := by decide
  simp only [base, cost, border, row, rim, acc] at hc
  have h : 2*x 0 ≤ x 1 := by
    by_contra! bad
    rw [hit1 bad] at hc
    have := hitNN s (x 0 + 2*x 1)
    have := hitNN s (2*x 0 + x 1)
    omega
  have h' : x 0 + 2*x 1 ≤ s := by
    by_contra! bad
    rw [hit1 bad, hit0 h] at hc
    have := hitNN s (2*x 0 + x 1)
    omega
  linarith

theorem two_achieves : count 2 (fun i => if i = 0 then 2/5 else 4/5) 2 = 1 := by
  norm_num [count, acc, two, tri]

end Ellipse
end

noncomputable section
namespace Ellipse
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- Count by picking positions from a list, independently of their point labels.
def pick1 (b c : ℝ) : List ℝ → ℤ
  | [] => 0
  | a::l => pick1 b c l + tri a b c

def pick2 (c : ℝ) : List ℝ → ℤ
  | [] => 0
  | b::l => pick2 c l + pick1 b c l

def triangles : List ℝ → ℤ
  | [] => 0
  | c::l => triangles l + pick2 c l

private lemma swapTri (a b c : ℝ) : tri a b c = tri a c b := by
  simp only [tri, add_comm b c, and_comm]

private lemma swapPick (b c : ℝ) (l : List ℝ) : pick1 b c l = pick1 c b l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pick1, pick1, ih, swapTri a b c]

private lemma swapLeft (a b c : ℝ) : tri a b c = tri b a c := by
  simp only [tri, add_comm a b, and_left_comm]

private lemma perm1 (b c : ℝ) {l r : List ℝ} (h : l.Perm r) : pick1 b c l = pick1 b c r := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [pick1, ih]
  | swap => simp only [pick1]; ring
  | trans _ _ e f => exact e.trans f

private lemma perm2 (c : ℝ) {l r : List ℝ} (h : l.Perm r) : pick2 c l = pick2 c r := by
  induction h with
  | nil => rfl
  | cons a p ih => simp only [pick2, ih, perm1 a c p]
  | swap a b => simp only [pick2, pick1, swapLeft a b c]; ring
  | trans _ _ e f => exact e.trans f

theorem permTri {l r : List ℝ} (h : l.Perm r) : triangles l = triangles r := by
  induction h with
  | nil => rfl
  | cons a p ih => simp only [triangles, ih, perm2 a p]
  | swap a b => simp only [triangles, pick2, swapPick a b]; ring
  | trans _ _ e f => exact e.trans f

def labels (s : ℝ) (x : ℕ → ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 => (s-x n) :: x n :: labels s x n

private def part (s a b c : ℝ) :=
  tri a b c + tri (s-a) b c + tri a (s-b) c + tri (s-a) (s-b) c

private lemma pick1_eq (s : ℝ) (x : ℕ → ℝ) (n : ℕ) (b c : ℝ) :
    pick1 b c (labels s x n) =
      acc n (fun i => tri (x i) b c + tri (s-x i) b c) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [labels, pick1, pick1, ih, acc]; ring

private lemma pick2_eq (s : ℝ) (x : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    pick2 c (labels s x n) = acc n (fun i =>
      tri (x i) (s-x i) c + acc i (fun l => part s (x l) (x i) c)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have aux (k : ℕ) :
        acc k (fun i => tri (x i) (x n) c + tri (s-x i) (x n) c) +
        acc k (fun i => tri (x i) (s-x n) c + tri (s-x i) (s-x n) c) =
        acc k (fun i => part s (x i) (x n) c) := by
      induction k with
      | zero => rfl
      | succ k hh =>
        simp only [acc, part] at hh ⊢
        linarith only [hh]
    rw [labels, pick2, pick2, ih, pick1, pick1_eq, pick1_eq, acc]
    linarith only [aux n]

theorem triangles_labels (s : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    triangles (labels s x n) = count s x n := by
  unfold count
  induction n with
  | zero => rfl
  | succ n ih =>
    have parts (b : ℝ) (k : ℕ) :
        acc k (fun l => part s (x l) b (x n)) +
        acc k (fun l => part s (x l) b (s-x n)) =
        acc k (fun l => three s (x l) b (x n)) := by
      induction k with
      | zero => rfl
      | succ k hh =>
        simp only [acc]
        unfold part three at *
        linarith only [hh]
    have aux (k : ℕ) :
        acc k (fun i => tri (x i) (s-x i) (x n) + acc i (fun l => part s (x l) (x i) (x n))) +
        acc k (fun i => tri (x i) (s-x i) (s-x n) + acc i (fun l => part s (x l) (x i) (s-x n))) +
        acc k (fun i => tri (x i) (x n) (s-x n) + tri (s-x i) (x n) (s-x n)) =
        acc k (fun i => two s (x i) (x n) + acc i fun l => three s (x l) (x i) (x n)) := by
      induction k with
      | zero => rfl
      | succ k hh =>
        simp only [acc]
        unfold two at *
        linarith only [hh, parts (x k) k]
    rw [labels, triangles, triangles, ih, pick2, pick2_eq, pick2_eq, pick1_eq, acc]
    linarith only [aux n]

-- A permutation of the point labels and a swap within any pair preserve the count.
theorem flatten_pairs {n : ℕ} (d : Fin n → List ℝ) (p : Equiv.Perm (Fin n))
    (s : ℝ) (x : ℕ → ℝ) (h : ∀ i : Fin n, (d (p i)).Perm [s-x i.val, x i.val]) :
    triangles ((List.finRange n).flatMap d) = count s x n := by
  have hp : (List.finRange n).Perm ((List.finRange n).reverse.map p) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      (List.Nodup.map p.injective (List.nodup_reverse.mpr (List.nodup_finRange n)))).mpr
    intro i
    exact ⟨fun _ => List.mem_map.mpr ⟨p.symm i, by simp, p.apply_symm_apply i⟩,
      fun _ => List.mem_finRange i⟩
  have e := hp.flatMap_right d
  rw [List.flatMap_map] at e
  have h' : ((List.finRange n).flatMap d).Perm
      ((List.finRange n).reverse.flatMap (fun i => [s-x i.val, x i.val])) :=
    e.trans (List.Perm.flatMap_left _ (fun i _ => h i))
  have aux (m : ℕ) : (List.finRange m).reverse.flatMap
      (fun i => [s-x i.val, x i.val]) = labels s x m := by
    have q : (List.finRange m).reverse.flatMap (fun i => [s-x i.val, x i.val]) =
        (List.ofFn (fun i : Fin m => [s-x i.val, x i.val])).reverse.flatten := by
      rw [List.ofFn_eq_map, ← List.map_reverse, List.flatMap_def]
    rw [q]
    clear q
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatten_cons, labels]
      exact congrArg (fun l => (s-x m) :: x m :: l) ih
  rw [permTri h', aux, triangles_labels]

end Ellipse
end

noncomputable section
namespace Ellipse
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Point := ℝ × ℝ

-- Semimajor axis 1, semiminor axis √(1-e²), foci at (±e,0).
def OnEllipse (e : ℝ) (p : Point) : Prop :=
  (1-e^2) * p.1^2 + p.2^2 = 1-e^2

def dist (e : ℝ) (p : Point) := Real.sqrt ((p.1-e)^2 + p.2^2)
def near (e : ℝ) (p : Point) := min (dist e p) (dist (-e) p)

def distances {n : ℕ} (e : ℝ) (P : Fin n → Point) :=
  (List.finRange n).flatMap (fun i => [dist e (P i), dist (-e) (P i)])

def K {n : ℕ} (e : ℝ) (P : Fin n → Point) := triangles (distances e P)

variable {e : ℝ} {p : Point} {n : ℕ}

lemma focusFacts (h0 : 0 ≤ e) (h1 : e < 1) (h : OnEllipse e p) :
    dist e p = 1-e*p.1 ∧ dist (-e) p = 1+e*p.1 ∧
      1-e ≤ near e p ∧ near e p ≤ 1 := by
  unfold OnEllipse at h
  have pos : 0 < 1-e^2 := by nlinarith
  have sq : p.1^2 ≤ 1 := by
    by_contra! bad
    have lt := mul_lt_mul_of_pos_left bad pos
    linarith [sq_nonneg p.2]
  have a : -e ≤ e*p.1 := by nlinarith [mul_le_mul_of_nonneg_left (show -1 ≤ p.1 by nlinarith) h0]
  have b : e*p.1 ≤ e := by nlinarith [mul_le_mul_of_nonneg_left (show p.1 ≤ 1 by nlinarith) h0]
  have d : dist e p = 1-e*p.1 := by
    unfold dist
    rw [show (p.1-e)^2+p.2^2 = (1-e*p.1)^2 by linear_combination h]
    exact Real.sqrt_sq (by linarith)
  have f : dist (-e) p = 1+e*p.1 := by
    unfold dist
    rw [show (p.1- -e)^2+p.2^2 = (1+e*p.1)^2 by linear_combination h]
    exact Real.sqrt_sq (by linarith)
  refine ⟨d,f,?_⟩
  unfold near
  rw [d,f,min_def]
  split <;> constructor <;> linarith

lemma pairPerm (h0 : 0 ≤ e) (h1 : e < 1) (h : OnEllipse e p) :
    [dist e p, dist (-e) p].Perm [2-near e p, near e p] := by
  obtain ⟨d,f,_⟩ := focusFacts h0 h1 h
  have sum : dist e p + dist (-e) p = 2 := by linarith
  unfold near
  rcases le_total (dist e p) (dist (-e) p) with le | le
  · rw [min_eq_left le, show 2 - dist e p = dist (-e) p by linarith]
    exact List.Perm.swap _ _ _
  · rw [min_eq_right le, show 2 - dist (-e) p = dist e p by linarith]

/-- Sort by the actual nearer distance. Extending the finite vector by 1
is solely to state global monotonicity of the auxiliary sequence. -/
theorem sortedLengths {P : Fin n → Point} (h0 : 0 ≤ e) (h1 : e < 1)
    (onE : ∀ i, OnEllipse e (P i)) :
    ∃ x : ℕ → ℝ, Monotone x ∧ 1-e ≤ x 0 ∧ (∀ i < n, 2*x i ≤ 2) ∧
      K e P = count 2 x n := by
  let f : Fin n → ℝ := fun i => near e (P i)
  let σ := Tuple.sort f
  let x := fun i : ℕ => if h : i < n then f (σ ⟨i,h⟩) else 1
  have bounds (i : Fin n) : 1-e ≤ f i ∧ f i ≤ 1 := (focusFacts h0 h1 (onE i)).2.2
  have bx (i : ℕ) : 1-e ≤ x i ∧ x i ≤ 1 := by
    unfold x
    split
    · exact bounds _
    · constructor <;> linarith
  refine ⟨x, ?_, (bx 0).1, fun i _ => by linarith [(bx i).2], ?_⟩
  · intro i j hij
    by_cases h : j < n
    · have g : i < n := lt_of_le_of_lt hij h
      simp only [x, dif_pos h, dif_pos g]
      exact Tuple.monotone_sort f (Fin.mk_le_mk.mpr hij)
    · simpa only [x, dif_neg h] using (bx i).2
  · apply flatten_pairs _ σ
    intro i
    simp only [x, dif_pos i.isLt, f]
    exact pairPerm h0 h1 (onE _)

-- Explicit coordinates for the construction. Reflect the first point in
-- the vertical axis, so two identical short lengths use distinct points.
def pointAt (e u : ℝ) (i : ℕ) : Point :=
  let t := (1-u)/e
  (if i = 0 then -t else t, Real.sqrt ((1-e^2)*(1-t^2)))

private lemma pointFacts {u : ℝ} (i : ℕ) (h0 : 0 < e) (h1 : e < 1)
    (lo : 1-e ≤ u) (hi : u ≤ 1) :
    OnEllipse e (pointAt e u i) ∧ near e (pointAt e u i) = u := by
  let t := (1-u)/e
  have tl : 0 ≤ t := div_nonneg (by linarith) h0.le
  have th : t ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
  have tex : e*t = 1-u := mul_div_cancel₀ _ h0.ne'
  have q : 0 ≤ (1-e^2)*(1-t^2) := mul_nonneg (by nlinarith) (by nlinarith)
  have onE : OnEllipse e (pointAt e u i) := by
    change (1-e^2)*(if i = 0 then -t else t)^2 + (Real.sqrt ((1-e^2)*(1-t^2)))^2 = _
    rw [Real.sq_sqrt q]
    split <;> ring
  refine ⟨onE, ?_⟩
  obtain ⟨d,f,_⟩ := focusFacts h0.le h1 onE
  unfold near
  rw [d,f]
  change min (1-e*(if i = 0 then -t else t)) (1+e*(if i = 0 then -t else t)) = u
  split
  · rw [min_eq_right (by linarith)]; linarith
  · rw [min_eq_left (by linarith)]; linarith

theorem realize {x : ℕ → ℝ} (h0 : 0 < e) (h1 : e < 1) (first : x 0 < 1)
    (bounds : ∀ i < n, 1-e ≤ x i ∧ x i ≤ 1)
    (sep : ∀ i j : ℕ, 0 < i → i < j → j < n → x i < x j) :
    ∃ P : Fin n → Point, Function.Injective P ∧ (∀ i, OnEllipse e (P i)) ∧
      K e P = count 2 x n := by
  let P := fun i : Fin n => pointAt e (x i.val) i.val
  have facts (i : Fin n) : OnEllipse e (P i) ∧ near e (P i) = x i.val :=
    pointFacts i.val h0 h1 (bounds _ i.isLt).1 (bounds _ i.isLt).2
  have distinct (i j : Fin n) (lt : i.val < j.val) : P i ≠ P j := by
    intro eq
    by_cases g : i.val = 0
    · have v : j.val ≠ 0 := by omega
      have ab := congrArg Prod.fst eq
      simp only [P, pointAt, g, if_true, if_neg v] at ab
      have neg : 0 < (1-x 0)/e := div_pos (by linarith) h0
      have pos : 0 ≤ (1-x j.val)/e := div_nonneg (by linarith [(bounds _ j.isLt).2]) h0.le
      linarith
    · have ne := (sep _ _ (by omega : 0 < i.val) lt j.isLt).ne
      exact ne (by rw [← (facts i).2, ← (facts j).2, eq])
  refine ⟨P, ?_, fun i => (facts i).1, ?_⟩
  · intro i j h
    rcases lt_trichotomy i.val j.val with g | g | g
    · exact (distinct i j g h).elim
    · exact Fin.ext g
    · exact (distinct j i g h.symm).elim
  · apply flatten_pairs _ (Equiv.refl _)
    intro i
    have h := pairPerm h0.le h1 (facts i).1
    rw [(facts i).2] at h
    exact h
end Ellipse
end

noncomputable section
namespace Ellipse
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {e : ℝ} {n : ℕ}

/-- One quarter of the number of labelled triples, plus n - 2. -/
def limit (n : ℕ) : ℤ := ((2*n).choose 3 : ℤ) / 4 + (n : ℤ) - 2

lemma limit_eq (n : ℕ) : 4 * limit n = ((2*n).choose 3 : ℤ) + 4*((n:ℤ)-2) := by
  unfold limit
  have := four_baseline n
  omega

/-- A quantitative form valid at every eccentricity, with repetitions allowed. -/
theorem geometry_bound (hn : 3 ≤ n) (h0 : 0 ≤ e) (h1 : e < 1)
    (P : Fin n → Point) (hP : ∀ i, OnEllipse e (P i)) :
    F (n+2) * (1-e) * (8/7 : ℝ) ^ (limit n - K e P) ≤ 2 := by
  obtain ⟨x,hm,lo,hi,c⟩ := sortedLengths h0 h1 hP
  rw [c]
  have l : limit n - count 2 x n = (n:ℤ) - 2 - (count 2 x n - baseline n) := by
    have := limit_eq n
    have := four_baseline n
    omega
  rw [l]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo (Fnn _))
    (zpow_nonneg ratePos.le _)).trans (quantitative hn hm (by linarith) hi)

/-- Necessity, stated directly as in the question. -/
theorem conjecture (hn : 3 ≤ n) (h0 : 0 ≤ e) (h1 : e < 1)
    (below : e < 1 - 2 / (Nat.fib (n+2) : ℝ)) (P : Fin n → Point)
    (hP : ∀ i, OnEllipse e (P i)) : limit n < K e P := by
  by_contra! few
  have g := geometry_bound hn h0 h1 P hP
  have h := raise (show (0:ℤ) ≤ limit n - K e P by omega)
  rw [zpow_zero] at h
  have b : F (n+2) * (1-e) ≤ 2 :=
    (le_mul_of_one_le_right (mul_nonneg (Fnn _) (by linarith)) h).trans g
  have upper : 1-e ≤ 2 / F (n+2) :=
    (le_div_iff₀ (Fpos (by omega))).mpr (by linarith)
  change e < 1 - 2 / F (n+2) at below
  linarith

/-- Original author's Fibonacci construction, including distinctness of points. -/
theorem construction (hn : 3 ≤ n) (h1 : e < 1)
    (above : 1 - 2 / (Nat.fib (n+2) : ℝ) ≤ e) :
    ∃ P : Fin n → Point, Function.Injective P ∧ (∀ i, OnEllipse e (P i)) ∧
      K e P = limit n := by
  let a := 2 / F (n+2)
  have hF := Fpos (show 1 ≤ n+2 by omega)
  have ha : 0 < a := div_pos (by norm_num) hF
  have eq : a * F (n+2) = 2 := div_mul_cancel₀ _ hF.ne'
  have lt : a < 1 := by
    apply (div_lt_iff₀ hF).mpr
    have h : F 4 ≤ F (n+2) := Fmono (by omega)
    rw [Frec 2, Ftwo, Fthree] at h
    linarith
  change 1 - a ≤ e at above
  have h0 : 0 < e := by linarith
  have first : fibSeq a 0 < 1 := by rw [seqFirst]; exact lt
  have bounds : ∀ i < n, 1-e ≤ fibSeq a i ∧ fibSeq a i ≤ 1 := by
    intro i hi
    have left := seqMono ha (Nat.zero_le i)
    rw [seqFirst] at left
    have right := seqMono ha (by omega : i+2 ≤ n+1)
    have en : fibSeq a (n+1) = 2 := eq
    rw [seqRec a i, en] at right
    constructor
    · linarith
    · linarith [seqMono ha (by omega : i ≤ i+1)]
  have sep : ∀ i j : ℕ, 0 < i → i < j → j < n → fibSeq a i < fibSeq a j := by
    intro i j hi hj _
    obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
    exact (seqStrict ha k).trans_le (seqMono ha (by omega))
  obtain ⟨P,inj,onE,c⟩ := realize h0 h1 first bounds sep
  refine ⟨P,inj,onE,?_⟩
  rw [c]
  have := achieves hn ha eq.le
  have := limit_eq n
  omega

/-- The sharp threshold for n ≥ 3 on the ellipse of semimajor axis one. -/
theorem threshold (hn : 3 ≤ n) (h0 : 0 ≤ e) (h1 : e < 1) :
    (∃ P : Fin n → Point, Function.Injective P ∧ (∀ i, OnEllipse e (P i)) ∧
      K e P ≤ limit n) ↔ 1 - 2 / (Nat.fib (n+2) : ℝ) ≤ e := by
  constructor
  · rintro ⟨P,_,hP,hK⟩
    exact le_of_not_gt fun h => (conjecture hn h0 h1 h P hP).not_ge hK
  · intro h
    obtain ⟨P,hi,hP,hK⟩ := construction hn h1 h
    exact ⟨P,hi,hP,hK.le⟩

/-- Two points have a different sharp threshold. -/
theorem threshold_two (h0 : 0 ≤ e) (h1 : e < 1) :
    (∃ P : Fin 2 → Point, Function.Injective P ∧ (∀ i, OnEllipse e (P i)) ∧
      K e P ≤ 1) ↔ 3/5 ≤ e := by
  constructor
  · rintro ⟨P,_,hP,hK⟩
    obtain ⟨x,hm,lo,hi,c⟩ := sortedLengths h0 h1 hP
    rw [c] at hK
    have := two_necessary hm (by linarith) hi hK
    linarith
  · intro h
    let x := fun i : ℕ => if i = 0 then (2:ℝ)/5 else 4/5
    have b : ∀ i < 2, 1-e ≤ x i ∧ x i ≤ 1 := by
      intro i _
      unfold x
      split <;> constructor <;> linarith
    obtain ⟨P,hi,hP,c⟩ := realize (by linarith : 0 < e) h1
      (by norm_num [x] : x 0 < 1) b (by intro i j a b c; omega)
    exact ⟨P,hi,hP, c.trans_le two_achieves.le⟩

/-- The necessary direction also holds at n = 2, as asked in the post. -/
theorem original_question (hn : 2 ≤ n) (h0 : 0 ≤ e) (h1 : e < 1)
    (below : e < 1 - 2 / (Nat.fib (n+2) : ℝ)) (P : Fin n → Point)
    (inj : Function.Injective P) (hP : ∀ i, OnEllipse e (P i)) :
    ((2*n).choose 3 : ℤ) / 4 + (n : ℤ) - 2 < K e P := by
  rcases eq_or_lt_of_le hn with rfl | h
  · have hf : Nat.fib (2+2) = 3 := by decide
    rw [hf] at below
    norm_num at below
    change (1:ℤ) < K e P
    exact lt_of_not_ge fun hK => (show ¬(3/5:ℝ) ≤ e by linarith)
      ((threshold_two h0 h1).mp ⟨P,inj,hP,hK⟩)
  · exact conjecture h h0 h1 below P hP

#print axioms original_question
#print axioms geometry_bound
#print axioms conjecture
#print axioms construction
#print axioms threshold
#print axioms threshold_two

end Ellipse
end
