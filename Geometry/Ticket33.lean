module

public import Geometry.Ticket32
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.LinearCombination
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 33. Поворот в плоскости двух последних осей (PDF 68–69).
Формулы на плоскости применимы и к уравнению кривой в билете 34.
-/

@[expose] public section
noncomputable section

open Real Module Geometry.Ticket32

namespace Geometry.Ticket33

/-- (33.1). Полярное представление, включая начало координат. -/
lemma polar (x y : ℝ) : ∃ t : ℝ, x = √(x ^ 2 + y ^ 2) * cos t ∧ y = √(x ^ 2 + y ^ 2) * sin t := by
  let z : ℂ := ⟨x, y⟩
  have hn : √(x ^ 2 + y ^ 2) = ‖z‖ := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
  refine ⟨z.arg, ?_⟩
  rw [hn]
  by_cases h : z = 0
  · have hx : x = 0 := congrArg Complex.re h
    have hy : y = 0 := congrArg Complex.im h
    simp [h, hx, hy]
  rw [Complex.cos_arg h, Complex.sin_arg]
  simp [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h), z]

lemma angle_unique {r a b : ℝ} (hr : 0 < r)
    (hx : r * cos a = r * cos b) (hy : r * sin a = r * sin b) :
    ∃ k : ℤ, (k : ℝ) * (2 * π) = a - b := by
  rw [← cos_eq_one_iff, cos_sub, mul_left_cancel₀ hr.ne' hx, mul_left_cancel₀ hr.ne' hy,
    ← sq, ← sq, cos_sq_add_sin_sq]

def X (t x y : ℝ) := cos t * x - sin t * y
def Y (t x y : ℝ) := sin t * x + cos t * y

lemma polar_change (r a t : ℝ) :
    X (-t) (r * cos a) (r * sin a) = r * cos (a - t) ∧
    Y (-t) (r * cos a) (r * sin a) = r * sin (a - t) := by
  simp only [X, Y, cos_neg, sin_neg, cos_sub, sin_sub]
  constructor <;> ring

/-- (33.2). Обратный поворот. -/
lemma inverse (t x y : ℝ) :
    X t (X (-t) x y) (Y (-t) x y) = x ∧ Y t (X (-t) x y) (Y (-t) x y) = y := by
  simp only [X, Y, cos_neg, sin_neg]
  constructor
  · linear_combination x * cos_sq_add_sin_sq t
  · linear_combination y * cos_sq_add_sin_sq t

lemma unit (t x y : ℝ) : X t x y ^ 2 + Y t x y ^ 2 = x ^ 2 + y ^ 2 := by
  unfold X Y
  linear_combination (x ^ 2 + y ^ 2) * cos_sq_add_sin_sq t

/-- Столбцы (a,b), (c,d). Ортогональность и знак определителя однозначно
задают второй столбец, даже без отдельного условия на его длину. -/
lemma so_two (a b c d : ℝ) (hu : a ^ 2 + b ^ 2 = 1) (ho : a * c + b * d = 0)
    (hd : a * d - b * c = 1) : ∃ t : ℝ, a = cos t ∧ b = sin t ∧ c = -sin t ∧ d = cos t := by
  obtain ⟨t, h, k⟩ := polar a b
  rw [hu, sqrt_one, one_mul] at h k
  refine ⟨t, h, k, ?_, ?_⟩
  · rw [← k]
    linear_combination a * ho - b * hd - c * hu
  · rw [← h]
    linear_combination b * ho + a * hd - d * hu

def mixed (a b p t : ℝ) := (b - a) * sin (2 * t) + 2 * p * cos (2 * t)

lemma allowed (a b p t : ℝ) (hp : p ≠ 0) (h : mixed a b p t = 0) : sin (2 * t) ≠ 0 := by
  intro hz
  have hc : cos (2 * t) = 0 := by
    unfold mixed at h
    rw [hz, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hp)
  have := sin_sq_add_cos_sq (2 * t)
  simp [hz, hc] at this

/-- (33.4). Котангенс принимает любое значение на (0, π). -/
lemma cot_solution (v : ℝ) : ∃ w ∈ Set.Ioo (0 : ℝ) π, cos w / sin w = v := by
  refine ⟨π / 2 - arctan v, ⟨sub_pos.mpr (arctan_lt_pi_div_two _), ?_⟩, ?_⟩
  · linarith [neg_pi_div_two_lt_arctan v]
  · rw [cos_pi_div_two_sub, sin_pi_div_two_sub, ← tan_eq_sin_div_cos, tan_arctan]

lemma choose_angle (a b p : ℝ) : ∃ t, mixed a b p t = 0 := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [mixed, hp]⟩
  by_cases he : a = b
  · exact ⟨π / 4, by simp [mixed, he, show 2 * (π / 4) = π / 2 by ring]⟩
  obtain ⟨w, hw, h⟩ := cot_solution ((a - b) / (2 * p))
  have eq := (div_eq_div_iff (sin_pos_of_pos_of_lt_pi hw.1 hw.2).ne'
    (mul_ne_zero two_ne_zero hp)).mp h
  refine ⟨w / 2, ?_⟩
  rw [mixed, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  linear_combination eq

def first (a b p t : ℝ) := a * cos t ^ 2 + 2 * p * cos t * sin t + b * sin t ^ 2
def last (a b p t : ℝ) := a * sin t ^ 2 - 2 * p * cos t * sin t + b * cos t ^ 2

lemma collect (a b p t y z : ℝ) :
    a * X t y z ^ 2 + b * Y t y z ^ 2 + 2 * p * X t y z * Y t y z =
    first a b p t * y ^ 2 + last a b p t * z ^ 2 + mixed a b p t * y * z := by
  unfold X Y first last mixed
  rw [sin_two_mul, cos_two_mul']
  ring

lemma plane (a b p : ℝ) : ∃ t l m : ℝ, ∀ y z : ℝ,
    a * X t y z ^ 2 + b * Y t y z ^ 2 + 2 * p * X t y z * Y t y z =
      l * y ^ 2 + m * z ^ 2 := by
  obtain ⟨t, h⟩ := choose_angle a b p
  refine ⟨t, first a b p t, last a b p t, fun y z ↦ ?_⟩
  rw [collect, h, zero_mul, zero_mul, add_zero]

/-- (33.3). В ортонормированных координатах билета 32 меняются только y и z. -/
theorem theorem33_1 (Q : Matrix (Fin 3) (Fin 3) ℝ) (h : Q.transpose = Q) :
    ∃ e : Basis (Fin 3) ℝ E, Orthonormal ℝ e ∧ ∃ t a b c : ℝ, ∀ x y z : ℝ,
      q Q (x • e 0 + X t y z • e 1 + Y t y z • e 2) =
        a * x ^ 2 + b * y ^ 2 + c * z ^ 2 := by
  obtain ⟨e, he, form⟩ := theorem32_1 Q h
  obtain ⟨t, l, m, hm⟩ := plane (B Q (e 1) (e 1)) (B Q (e 2) (e 2)) (B Q (e 1) (e 2))
  refine ⟨e, he, t, B Q (e 0) (e 0), l, m, fun x y z ↦ ?_⟩
  rw [form]
  linear_combination hm y z

#print axioms plane
#print axioms theorem33_1

end Geometry.Ticket33
