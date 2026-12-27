module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 13. Скалярное произведение и норма (PDF 28–29).
На V заранее не заданы ни норма, ни топология. Используем только (13.1).
-/

@[expose] public section
noncomputable section

open Real

namespace Geometry.Ticket13

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Scalar (B : V → V → ℝ) : Prop where
  nn : ∀ v, 0 ≤ B v v
  definite : ∀ v, B v v = 0 ↔ v = 0
  sym : ∀ u v, B u v = B v u
  left : ∀ u v w (t : ℝ), B (u + t • v) w = B u w + t * B v w

structure IsNorm (N : V → ℝ) : Prop where
  nn : ∀ v, 0 ≤ N v
  definite : ∀ v, N v = 0 ↔ v = 0
  scale : ∀ (t : ℝ) v, N (t • v) = |t| * N v
  triangle : ∀ u v, N (u + v) ≤ N u + N v

variable {B : V → V → ℝ} (h : Scalar B)

include h

lemma right (u v w : V) (t : ℝ) : B w (u + t • v) = B w u + t * B w v := by
  rw [h.sym, h.left, h.sym u, h.sym v]

lemma zero (u : V) : B 0 u = 0 := by
  have e := h.left 0 0 u 1
  simpa using e

lemma scale (u v : V) (t : ℝ) : B (t • u) v = t * B u v := by
  simpa only [zero_add, zero h, add_zero] using h.left 0 u v t

lemma quadratic (u v : V) (t : ℝ) :
    B (u + t • v) (u + t • v) = B v v * t ^ 2 + 2 * B u v * t + B u u := by
  rw [h.left, right h, right h, h.sym v u]
  ring

/-- Вычисляем значение в вершине параболы. После умножения на
положительный старший коэффициент получаем −D/4. -/
lemma vertex (u v : V) (hv : v ≠ 0) :
    let t := -(B u v) / B v v
    B v v * B (u + t • v) (u + t • v) = B u u * B v v - B u v ^ 2 := by
  have ne := mt (h.definite v).mp hv
  dsimp only
  rw [quadratic h]
  field_simp
  ring

theorem theorem13_1 (u v : V) : B u v ^ 2 ≤ B u u * B v v := by
  by_cases hv : v = 0
  · subst v
    rw [h.sym u 0, zero h, zero h]
    simp
  apply sub_nonneg.mp
  rw [← vertex h u v hv]
  exact mul_nonneg (h.nn _) (h.nn _)

/-- Случай равенства, включая нулевой второй вектор. -/
lemma equality (u v : V) :
    B u v ^ 2 = B u u * B v v ↔ v = 0 ∨ ∃ t : ℝ, u = t • v := by
  constructor
  · intro eq
    by_cases hv : v = 0
    · exact .inl hv
    let t := -(B u v) / B v v
    have e : B v v * B (u + t • v) (u + t • v) = 0 :=
      (vertex h u v hv).trans (sub_eq_zero.mpr eq.symm)
    have z := (h.definite _).mp ((mul_eq_zero.mp e).resolve_left (mt (h.definite v).mp hv))
    exact .inr ⟨-t, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left z⟩
  rintro (rfl | ⟨t, rfl⟩)
  · rw [h.sym u 0, zero h, zero h]
    ring
  rw [scale h, scale h, h.sym v (t • v), scale h]
  ring

omit h in
def N (B : V → V → ℝ) (u : V) := √(B u u)

lemma square (u : V) : N B u ^ 2 = B u u := sq_sqrt (h.nn u)

lemma bound (u v : V) : |B u v| ≤ N B u * N B v := by
  have nn (x : V) : 0 ≤ N B x := sqrt_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (nn u) (nn v))).mp
  rw [sq_abs, mul_pow, square h, square h]
  exact theorem13_1 h u v

theorem theorem13_2 : IsNorm (N B) where
  nn _ := sqrt_nonneg _
  definite v := (sqrt_eq_zero (h.nn v)).trans (h.definite v)
  scale t v := by
    unfold N
    rw [scale h, h.sym, scale h, ← mul_assoc, ← sq, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs]
  triangle u v := by
    have nn (x : V) : 0 ≤ N B x := sqrt_nonneg _
    apply (sq_le_sq₀ (nn _) (add_nonneg (nn u) (nn v))).mp
    have e := quadratic h u v 1
    rw [one_smul] at e
    rw [square h]
    nlinarith [square h u, square h v, (le_abs_self _).trans (bound h u v)]

omit h in
theorem theorem13_3 {f : V → ℝ} (hf : IsNorm f) (u v : V) :
    |f u - f v| ≤ f (u - v) := by
  have a := hf.triangle (u - v) v
  have b := hf.triangle (v - u) u
  have e : f (v - u) = f (u - v) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hf.scale (-1) (u - v)
  rw [sub_add_cancel] at a
  rw [sub_add_cancel, e] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma angle {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    let r := B u v / (N B u * N B v)
    r ∈ Set.Icc (-1 : ℝ) 1 ∧ arccos r ∈ Set.Icc (0 : ℝ) π ∧ cos (arccos r) = r := by
  have pos (x : V) (hx : x ≠ 0) : 0 < N B x :=
    lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (mt ((theorem13_2 h).definite x).mp hx))
  have hr := abs_le.mp (show |B u v / (N B u * N B v)| ≤ 1 by
    have hp := mul_pos (pos u hu) (pos v hv)
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact bound h u v)
  exact ⟨hr, ⟨arccos_nonneg _, arccos_le_pi _⟩, cos_arccos hr.1 hr.2⟩

#print axioms theorem13_1
#print axioms equality
#print axioms theorem13_2
#print axioms theorem13_3

end Geometry.Ticket13
