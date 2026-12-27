module

public import Geometry.Ticket34
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 36. Фокус, директриса и оптическое свойство (PDF 82–85).
Пишем c = ae. Подписанный квадрат второй полуоси равен a²(1 − e²).
Он положителен для эллипса и отрицателен для гиперболы.
-/

@[expose] public section
noncomputable section

open Real

namespace Geometry.Ticket36

def conic (a e x y : ℝ) := (1 - e ^ 2) * (a ^ 2 - x ^ 2) = y ^ 2
def distF (f x y : ℝ) := √((x - f) ^ 2 + y ^ 2)
def rho (a e s x y : ℝ) := distF (s * a * e) x y

lemma standard (a e b x y : ℝ) (ha : 0 < a) (hb : b ≠ 0)
    (h : b = a ^ 2 * (1 - e ^ 2)) :
    conic a e x y ↔ x ^ 2 / a ^ 2 + y ^ 2 / b = 1 := by
  unfold conic
  field_simp
  rw [h]
  constructor
  · intro k
    linear_combination -(a ^ 2) * k
  · intro k
    apply (mul_left_cancel₀ (pow_ne_zero 2 ha.ne'))
    linear_combination -k

lemma dist_sq (f x y : ℝ) : distF f x y ^ 2 = (x - f) ^ 2 + y ^ 2 :=
  sq_sqrt (by positivity)

lemma focus_sq (a e s x y : ℝ) (hs : s ^ 2 = 1) :
    conic a e x y ↔ rho a e s x y ^ 2 = (e * x - s * a) ^ 2 := by
  rw [rho, dist_sq, conic]
  constructor <;> intro h
  · linear_combination -h + (a ^ 2 * e ^ 2 - a ^ 2) * hs
  · linear_combination -h + (a ^ 2 * e ^ 2 - a ^ 2) * hs

lemma focus (a e s x y : ℝ) (hs : s ^ 2 = 1) :
    conic a e x y ↔ rho a e s x y = |e * x - s * a| := by
  rw [focus_sq a e s x y hs, ← sq_abs (e * x - s * a)]
  exact sq_eq_sq₀ (sqrt_nonneg _) (abs_nonneg _)

/-- (36.11). Расстояние до вертикальной прямой равно модулю разности абсцисс. -/
theorem theorem36_8 (a e s x y : ℝ) (he : 0 < e) (hs : s ^ 2 = 1) :
    conic a e x y ↔ rho a e s x y = e * |x - s * a / e| := by
  rw [focus a e s x y hs]
  conv_rhs => rhs; lhs; rw [← abs_of_pos he]
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ he.ne']

lemma center_focus (a e s x y : ℝ) (hs : s ^ 2 = 1) :
    conic a e x y ↔ (x - s * a * e) ^ 2 + y ^ 2 =
      (e * (x - s * a * e) + s * (a * e ^ 2 - a)) ^ 2 := by
  rw [focus_sq a e s x y hs, rho, dist_sq]
  ring_nf

lemma focal_gap (a e s : ℝ) (he : 0 < e) (hs : s ^ 2 = 1) :
    |s * a * e - s * a / e| = |a * e ^ 2 - a| / e := by
  have eq : s * a * e - s * a / e = s * (a * e ^ 2 - a) / e := by field_simp
  have h : |s| = 1 := by rw [← sqrt_sq_eq_abs, hs, sqrt_one]
  rw [eq, abs_div, abs_mul, h, one_mul, abs_of_pos he]

lemma parabola (p x y : ℝ) : y ^ 2 = 2 * p * x ↔ distF (p / 2) x y = |x + p / 2| := by
  rw [← sq_eq_sq₀ (show 0 ≤ distF _ _ _ from sqrt_nonneg _) (abs_nonneg _), dist_sq, sq_abs]
  constructor <;> intro h <;> linarith

lemma circle (a x y : ℝ) (ha : 0 ≤ a) : conic a 0 x y ↔ distF 0 x y = a := by
  simpa [rho, abs_of_nonneg ha] using focus a 0 1 x y (by norm_num)

/-- (36.15) справедливо и вне кривой. -/
lemma diff (a e x y : ℝ) :
    rho a e (-1) x y ^ 2 - rho a e 1 x y ^ 2 = 4 * a * e * x := by
  rw [rho, rho, dist_sq, dist_sq]
  ring

lemma inside {a e x y : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hl : e < 1)
    (h : conic a e x y) : -a < e * x ∧ e * x < a := by
  have hp : 0 < 1 - e ^ 2 := by nlinarith
  have hx : 0 ≤ a ^ 2 - x ^ 2 := nonneg_of_mul_nonneg_right
    (h.symm ▸ sq_nonneg y : 0 ≤ (1 - e ^ 2) * (a ^ 2 - x ^ 2)) hp
  have hy : (e * x) ^ 2 < a ^ 2 := by
    nlinarith [mul_pos hp (sq_pos_of_pos ha), mul_nonneg (sq_nonneg e) hx]
  constructor <;> nlinarith

lemma outside {a e x y : ℝ} (ha : 0 < a) (he : 1 < e)
    (h : conic a e x y) : e * x < -a ∨ a < e * x := by
  have hp : 0 < e ^ 2 - 1 := by nlinarith
  have hx : 0 ≤ x ^ 2 - a ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ hp
    unfold conic at h
    nlinarith [sq_nonneg y]
  have hy : a ^ 2 < (e * x) ^ 2 := by
    nlinarith [mul_pos hp (sq_pos_of_pos ha), mul_nonneg (sq_nonneg e) hx]
  by_contra! hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2)]

theorem theorem36_9_ellipse (a e x y : ℝ) (ha : 0 < a) (he : 0 ≤ e) (hl : e < 1) :
    conic a e x y ↔ rho a e (-1) x y + rho a e 1 x y = 2 * a := by
  constructor
  · intro h
    obtain ⟨l, r⟩ := inside ha he hl h
    rw [(focus a e (-1) x y (by norm_num)).mp h, (focus a e 1 x y (by norm_num)).mp h,
      abs_of_pos (by linarith : 0 < e * x - -1 * a), abs_of_neg (by linarith)]
    ring
  intro sum
  have delta : rho a e (-1) x y - rho a e 1 x y = 2 * e * x := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero ha.ne')
    linear_combination diff a e x y - (rho a e (-1) x y - rho a e 1 x y) * sum
  rw [focus_sq a e (-1) x y (by norm_num)]
  exact congrArg (fun t : ℝ ↦ t ^ 2) (by linarith)

theorem theorem36_9_hyperbola (a e x y : ℝ) (ha : 0 < a) (he : 1 < e) :
    conic a e x y ↔ |rho a e (-1) x y - rho a e 1 x y| = 2 * a := by
  constructor
  · intro h
    rw [(focus a e (-1) x y (by norm_num)).mp h, (focus a e 1 x y (by norm_num)).mp h]
    rcases outside ha he h with l | r
    · rw [abs_of_neg (by linarith : e * x - -1 * a < 0),
        abs_of_neg (by linarith : e * x - 1 * a < 0), abs_of_neg (by linarith)]
      ring
    rw [abs_of_pos (by linarith : 0 < e * x - -1 * a),
      abs_of_pos (by linarith : 0 < e * x - 1 * a), abs_of_pos (by linarith)]
    ring
  intro delta
  rw [focus_sq a e (-1) x y (by norm_num), sq_eq_sq_iff_eq_or_eq_neg]
  rcases (abs_eq (by positivity : 0 ≤ 2 * a)).mp delta with d | d
  · have s : rho a e (-1) x y + rho a e 1 x y = 2 * e * x := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero ha.ne')
      linear_combination diff a e x y - (rho a e (-1) x y + rho a e 1 x y) * d
    left; linarith
  · have s : rho a e (-1) x y + rho a e 1 x y = -(2 * e * x) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero ha.ne')
      linear_combination -diff a e x y + (rho a e (-1) x y + rho a e 1 x y) * d
    right; linarith

/-- Синус острого или прямого угла через определитель с Jn, формула (36.16). -/
def sine (u v p q : ℝ) :=
  |u * p - v * (-q)| / (√(u ^ 2 + v ^ 2) * √(p ^ 2 + q ^ 2))

def angle (u v p q : ℝ) := arcsin (sine u v p q)

lemma projection (u v p q : ℝ) : sine u v p q =
    |u * p + v * q| / (√(u ^ 2 + v ^ 2) * √(p ^ 2 + q ^ 2)) := by
  simp [sine]

lemma optical {a e x y : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hne : e ≠ 1)
    (h : conic a e x y) (s : ℝ) (hs : s ^ 2 = 1) :
    sine (s * a * e - x) (-y) (x / a ^ 2) (y / (a ^ 2 * (1 - e ^ 2))) =
      1 / (a * √((x / a ^ 2) ^ 2 + (y / (a ^ 2 * (1 - e ^ 2))) ^ 2)) := by
  have hb : a ^ 2 * (1 - e ^ 2) ≠ 0 := by
    apply mul_ne_zero (by positivity)
    rcases hne.lt_or_gt with l | r <;> nlinarith
  have ha' := (standard a e _ x y ha hb rfl).mp h
  have eq : (s * a * e - x) * (x / a ^ 2) + -y * (y / (a ^ 2 * (1 - e ^ 2))) =
      s * (e * x - s * a) / a := by
    rw [show s * (e * x - s * a) / a = s * e * x / a - 1 by
      field_simp; linear_combination -a * hs]
    rw [sub_mul, neg_mul, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
    have hx : s * a * e * x / a ^ 2 = s * e * x / a := by field_simp
    rw [hx, ← sq, ← sq]
    linarith
  have nz : e * x - s * a ≠ 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show s ^ 2 = 1 ^ 2 by simpa using hs) with rfl | rfl
    all_goals
      rcases hne.lt_or_gt with l | r
      · obtain ⟨hl, hr⟩ := inside ha he l h
        linarith
      · rcases outside ha r h with hl | hr <;> linarith
  have dist : √((s * a * e - x) ^ 2 + (-y) ^ 2) = |e * x - s * a| := by
    rw [sub_sq_comm, neg_sq]
    exact (focus a e s x y hs).mp h
  have one : |s| = 1 := by rw [← sqrt_sq_eq_abs, hs, sqrt_one]
  rw [projection, eq, abs_div, abs_mul, one, one_mul, abs_of_pos ha, dist]
  have := abs_pos.mpr nz
  field_simp

theorem theorem36_10 {a e x y : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hne : e ≠ 1)
    (h : conic a e x y) :
    angle (-1 * a * e - x) (-y) (x / a ^ 2) (y / (a ^ 2 * (1 - e ^ 2))) =
    angle (1 * a * e - x) (-y) (x / a ^ 2) (y / (a ^ 2 * (1 - e ^ 2))) := by
  rw [angle, angle, optical ha he hne h (-1) (by norm_num), optical ha he hne h 1 (by norm_num)]

lemma optical_parabola {p x y : ℝ} (hp : 0 < p) (h : y ^ 2 = 2 * p * x) :
    angle (p / 2 - x) (-y) (-p) y = angle 1 0 (-p) y := by
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (h ▸ sq_nonneg y) (by positivity)
  have he : (p / 2 - x) * -p + -y * y = -(p * (x + p / 2)) := by linarith
  have hd : √((p / 2 - x) ^ 2 + (-y) ^ 2) = x + p / 2 := by
    rw [sub_sq_comm, neg_sq]
    exact ((parabola p x y).mp h).trans (abs_of_pos (by positivity))
  rw [angle, angle, projection, projection, hd, he, abs_neg, abs_mul, abs_of_pos hp,
    abs_of_pos (by positivity : 0 < x + p / 2)]
  simp only [one_mul, zero_mul, add_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
    sqrt_one, abs_neg, abs_of_pos hp]
  field_simp

/-- Берём b равным квадрату второй полуоси со знаком плюс или минус.
Условие b < a² исключает окружность. -/
lemma eccentricity (a b : ℝ) (ha : 0 < a) (hb : b < a ^ 2) :
    ∃ e : ℝ, 0 < e ∧ b = a ^ 2 * (1 - e ^ 2) ∧ (0 < b → e < 1) ∧ (b < 0 → 1 < e) := by
  let e := √(a ^ 2 - b) / a
  have he : 0 < e := div_pos (sqrt_pos.mpr (sub_pos.mpr hb)) ha
  have k : b = a ^ 2 * (1 - e ^ 2) := by
    unfold e
    rw [div_pow, sq_sqrt (sub_pos.mpr hb).le]
    field_simp
    ring
  refine ⟨e, he, k, ?_, ?_⟩
  · intro h
    have := pos_of_mul_pos_right (k ▸ h : 0 < a ^ 2 * (1 - e ^ 2)) (sq_nonneg _)
    nlinarith
  · intro h
    by_contra! hle
    have hh : 0 ≤ 1 - e ^ 2 := by nlinarith
    linarith [mul_nonneg (sq_nonneg a) hh]

lemma vertex (p : ℝ) (hp : 0 < p) : angle 1 0 (-p) 0 = π / 2 := by
  simp [angle, sine, sqrt_sq_eq_abs, abs_of_pos hp, hp.ne']

#print axioms theorem36_8
#print axioms theorem36_9_ellipse
#print axioms theorem36_9_hyperbola
#print axioms theorem36_10
#print axioms optical_parabola

end Geometry.Ticket36
