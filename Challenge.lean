module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sharp bounds for triangles among elliptic focal distances

For n points take the two focal lengths of each point in order. Count triples
of distinct positions satisfying all three strict triangle inequalities.
Equal numerical lengths at different positions contribute separately.

The source is Nilotpal Kanti Sinha's Math Stack Exchange question 5153255
and his construction in answer 5153340. See the README for the precise
normalization, proof outline, provenance and the role of automation.

Only the six theorem proofs are intentionally left open in this file.
Each definition has its actual value. Solution supplies all six proofs.
-/

@[expose] public section
noncomputable section
namespace Ellipse
set_option autoImplicit false

/-- Indicator of a nondegenerate triangle with side lengths a, b, c. -/
def tri (a b c : ℝ) : ℤ :=
  if a < b+c ∧ b < a+c ∧ c < a+b then 1 else 0

/-- Number of eligible choices of one list position to complete the pair b, c. -/
def pick1 (b c : ℝ) : List ℝ → ℤ
  | [] => 0
  | a::l => pick1 b c l + tri a b c

/-- Number of eligible unordered pairs of positions to complete the length c. -/
def pick2 (c : ℝ) : List ℝ → ℤ
  | [] => 0
  | b::l => pick2 c l + pick1 b c l

/-- Count unordered triples of distinct positions, testing each triple once. -/
def triangles : List ℝ → ℤ
  | [] => 0
  | c::l => triangles l + pick2 c l

/-- A point in the real coordinate plane. -/
abbrev Point := ℝ × ℝ

/-- Ellipse centered at zero, with horizontal semimajor axis 1 and eccentricity e. -/
def OnEllipse (e : ℝ) (p : Point) : Prop :=
  (1-e^2) * p.1^2 + p.2^2 = 1-e^2

/-- Euclidean distance to the focus with coordinates (e, 0). -/
def dist (e : ℝ) (p : Point) := Real.sqrt ((p.1-e)^2 + p.2^2)

/-- The two distances per position, without collapsing ties or sorting. -/
def distances {n : ℕ} (e : ℝ) (P : Fin n → Point) :=
  (List.finRange n).flatMap (fun i => [dist e (P i), dist (-e) (P i)])

/-- Number of nondegenerate triangles from the labelled focal distances. -/
def K {n : ℕ} (e : ℝ) (P : Fin n → Point) := triangles (distances e P)

/-- The target count. The division is exact by Ellipse.four_baseline in Solution. -/
def limit (n : ℕ) : ℤ := ((2*n).choose 3 : ℤ) / 4 + (n : ℤ) - 2

/-- Fibonacci number as a real, indexed from F(0) = 0 and F(1) = 1. -/
def F (i : ℕ) : ℝ := Nat.fib i

variable {e : ℝ} {n : ℕ}

/-- The necessary direction also holds at n = 2, as asked in the post. -/
theorem original_question (hn : 2 ≤ n) (h0 : 0 ≤ e) (h1 : e < 1)
    (below : e < 1 - 2 / (Nat.fib (n+2) : ℝ)) (P : Fin n → Point)
    (inj : Function.Injective P) (hP : ∀ i, OnEllipse e (P i)) :
    ((2*n).choose 3 : ℤ) / 4 + (n : ℤ) - 2 < K e P := by
  sorry

/-- A quantitative form valid at every eccentricity, with repetitions allowed. -/
theorem geometry_bound (hn : 3 ≤ n) (h0 : 0 ≤ e) (h1 : e < 1)
    (P : Fin n → Point) (hP : ∀ i, OnEllipse e (P i)) :
    F (n+2) * (1-e) * (8/7 : ℝ) ^ (limit n - K e P) ≤ 2 := by
  sorry

/-- Necessity, stated directly as in the question. -/
theorem conjecture (hn : 3 ≤ n) (h0 : 0 ≤ e) (h1 : e < 1)
    (below : e < 1 - 2 / (Nat.fib (n+2) : ℝ)) (P : Fin n → Point)
    (hP : ∀ i, OnEllipse e (P i)) : limit n < K e P := by
  sorry

/-- Original author's Fibonacci construction, including distinctness of points. -/
theorem construction (hn : 3 ≤ n) (h1 : e < 1)
    (above : 1 - 2 / (Nat.fib (n+2) : ℝ) ≤ e) :
    ∃ P : Fin n → Point, Function.Injective P ∧ (∀ i, OnEllipse e (P i)) ∧
      K e P = limit n := by
  sorry

/-- The sharp threshold for n ≥ 3 on the ellipse of semimajor axis one. -/
theorem threshold (hn : 3 ≤ n) (h0 : 0 ≤ e) (h1 : e < 1) :
    (∃ P : Fin n → Point, Function.Injective P ∧ (∀ i, OnEllipse e (P i)) ∧
      K e P ≤ limit n) ↔ 1 - 2 / (Nat.fib (n+2) : ℝ) ≤ e := by
  sorry

/-- Two points have a different sharp threshold. -/
theorem threshold_two (h0 : 0 ≤ e) (h1 : e < 1) :
    (∃ P : Fin 2 → Point, Function.Injective P ∧ (∀ i, OnEllipse e (P i)) ∧
      K e P ≤ 1) ↔ 3/5 ≤ e := by
  sorry

end Ellipse
end
