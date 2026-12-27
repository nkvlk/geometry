module

public import Geometry.Ticket36.Lines
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 36. Прямые на поверхностях (PDF 79–80).
X,Y,Z и u,v,w — координаты точки и направления, поделённые на соответствующие
полуоси. Для параболоидов последнюю координату не делим. Параметр t один и тот же.
-/

@[expose] public section
noncomputable section

open Real

namespace Geometry.Ticket36

lemma scaled (x u a t : ℝ) : (x + t * u) / a = x / a + t * (u / a) := by
  rw [add_div, mul_div_assoc]

def C (x y z e : ℝ) := (x * z - e * y) / (1 + z ^ 2)
def S (x y z e : ℝ) := (y * z + e * x) / (1 + z ^ 2)

/-- (36.6). Условие на нормированное направление и два разных решения. -/
lemma solve (x y z u v : ℝ) (h : x ^ 2 + y ^ 2 = 1 + z ^ 2) :
    (u ^ 2 + v ^ 2 = 1 ∧ x * u + y * v = z) ↔
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ u = C x y z e ∧ v = S x y z e := by
  have hn : 1 + z ^ 2 ≠ 0 := by positivity
  constructor
  · rintro ⟨hu, hz⟩
    have d : (x * v - y * u) ^ 2 = 1 ^ 2 := by
      linear_combination (u ^ 2 + v ^ 2) * h + (1 + z ^ 2) * hu - (x * u + y * v + z) * hz
    refine ⟨_, sq_eq_sq_iff_eq_or_eq_neg.mp d, ?_, ?_⟩
    · rw [C, eq_div_iff hn]
      linear_combination x * hz - u * h
    · rw [S, eq_div_iff hn]
      linear_combination y * hz - v * h
  rintro ⟨e, he, rfl, rfl⟩
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  unfold C S
  constructor
  · field_simp
    linear_combination (z ^ 2 + e ^ 2) * h + (1 + z ^ 2) * he2
  · field_simp
    linear_combination z * h

lemma different (x y z : ℝ) (h : x ^ 2 + y ^ 2 = 1 + z ^ 2) :
    (C x y z 1, S x y z 1) ≠ (C x y z (-1), S x y z (-1)) := by
  have hn : 1 + z ^ 2 ≠ 0 := by positivity
  intro eq
  have e := (div_left_inj₀ hn).mp (congrArg Prod.fst eq : C x y z 1 = C x y z (-1))
  have f := (div_left_inj₀ hn).mp (congrArg Prod.snd eq : S x y z 1 = S x y z (-1))
  have hx : x = 0 := by linarith
  have hy : y = 0 := by linarith
  rw [hx, hy] at h
  nlinarith [sq_nonneg z]

theorem theorem36_5 (x y z u v w : ℝ) (h : x ^ 2 + y ^ 2 = 1 + z ^ 2)
    (ne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    (∀ t : ℝ, (x + t * u) ^ 2 + (y + t * v) ^ 2 - (z + t * w) ^ 2 = 1) ↔
      w ≠ 0 ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ u / w = C x y z e ∧ v / w = S x y z e := by
  have test (t : ℝ) :
      (x + t * u) ^ 2 + (y + t * v) ^ 2 - (z + t * w) ^ 2 = 1 ↔
      poly2 (u ^ 2 + v ^ 2 - w ^ 2) (x * u + y * v - z * w) 0 t = 0 := by
    unfold poly2
    constructor <;> intro e <;> linarith
  simp only [test, all_iff, ← solve x y z (u / w) (v / w) h]
  constructor
  · rintro ⟨ha, hb, _⟩
    have hw : w ≠ 0 := by
      intro hw
      subst w
      have hu : u = 0 := by nlinarith [sq_nonneg v]
      have hv : v = 0 := by nlinarith [sq_nonneg u]
      simp [hu, hv] at ne
    exact ⟨hw, by field_simp; linarith, by field_simp; linarith⟩
  rintro ⟨hw, ha, hb⟩
  field_simp at ha hb
  exact ⟨by linarith, by linarith, trivial⟩

/-- (36.7). После нормировки u = 1 два знака дают разные вторые координаты. -/
theorem theorem36_6 (x y z u v w : ℝ) (h : x ^ 2 - y ^ 2 = 2 * z)
    (ne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    (∀ t : ℝ, (x + t * u) ^ 2 - (y + t * v) ^ 2 = 2 * (z + t * w)) ↔
      u ≠ 0 ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ v = e * u ∧ w = (x - e * y) * u := by
  have test (t : ℝ) :
      (x + t * u) ^ 2 - (y + t * v) ^ 2 = 2 * (z + t * w) ↔
      poly2 (u ^ 2 - v ^ 2) (x * u - y * v - w) 0 t = 0 := by
    unfold poly2
    constructor <;> intro e <;> linarith
  simp only [test, all_iff]
  constructor
  · rintro ⟨ha, hb, _⟩
    have hu : u ≠ 0 := by
      intro hu
      subst u
      have hv : v = 0 := by nlinarith
      subst v
      have hw : w = 0 := by linarith
      simp [hw] at ne
    refine ⟨hu, ?_⟩
    rcases (Ticket34.lines u v).mp ha with e | e
    · exact ⟨1, .inl rfl, by linarith, by rw [e] at hb ⊢; linarith⟩
    · exact ⟨-1, .inr rfl, by linarith, by rw [e] at hb ⊢; linarith⟩
  rintro ⟨_, e, he, rfl, rfl⟩
  rcases he with rfl | rfl <;> simp <;> ring

lemma cone (x y z t : ℝ) (h : x ^ 2 + y ^ 2 = z ^ 2) :
    (t * x) ^ 2 + (t * y) ^ 2 = (t * z) ^ 2 := by
  linear_combination t ^ 2 * h

lemma no_ellipsoid (x y z u v w : ℝ)
    (h : ∀ t : ℝ, (x + t * u) ^ 2 + (y + t * v) ^ 2 + (z + t * w) ^ 2 = 1) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have e : u ^ 2 + v ^ 2 + w ^ 2 = 0 := by linarith [h 0, h 1, h (-1)]
  exact ⟨by nlinarith [sq_nonneg v, sq_nonneg w], by nlinarith [sq_nonneg u, sq_nonneg w],
    by nlinarith [sq_nonneg u, sq_nonneg v]⟩

lemma no_bowl (x y z u v w : ℝ)
    (h : ∀ t : ℝ, (x + t * u) ^ 2 + (y + t * v) ^ 2 = 2 * (z + t * w)) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have e : u ^ 2 + v ^ 2 = 0 := by linarith [h 0, h 1, h (-1)]
  have hu : u = 0 := by nlinarith [sq_nonneg v]
  have hv : v = 0 := by nlinarith [sq_nonneg u]
  subst u v
  exact ⟨rfl, rfl, by linarith [h 0, h 1]⟩

lemma no_two_sheets (x y z u v w : ℝ)
    (h : ∀ t : ℝ, (x + t * u) ^ 2 - (y + t * v) ^ 2 - (z + t * w) ^ 2 = 1) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hu : u = 0 := by
    by_contra hn
    have ht := h (-x / u)
    rw [div_mul_cancel₀ _ hn, add_neg_cancel] at ht
    nlinarith [sq_nonneg (y + -x / u * v), sq_nonneg (z + -x / u * w)]
  subst u
  have e : v ^ 2 + w ^ 2 = 0 := by linarith [h 0, h 1, h (-1)]
  exact ⟨rfl, by nlinarith [sq_nonneg w], by nlinarith [sq_nonneg v]⟩

#print axioms theorem36_5
#print axioms theorem36_6

end Geometry.Ticket36
