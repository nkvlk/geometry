module

public import Geometry.Ticket33
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 34. Классификация кривых второго порядка (PDF 70–72).
Смена координат записана цепочкой элементарных движений. Равносильность
уравнений в одних координатах проверяется поточечно.
-/

@[expose] public section
noncomputable section

open Real Matrix Geometry.Ticket31 Geometry.Ticket33

namespace Geometry.Ticket34

section Center
variable {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (d H : ι → ℝ) (c : ℝ)

/-- Симметрия относительно H в точках множества нулей. -/
def Center := ∀ y, value Q d c (H + y) = 0 → value Q d c (H - y) = 0

/-- Отсутствие содержащей гиперплоскости. -/
def Full := ∀ u v : ι → ℝ, (∀ x, value Q d c x = 0 → u ⬝ᵥ (x - v) = 0) → u = 0

lemma shift (hs : Qᵀ = Q) (y : ι → ℝ) :
    value Q d c (H + y) = quad Q y + 2 * ((Q *ᵥ H + d) ⬝ᵥ y) + value Q d c H := by
  classical
  simpa only [value, newQ, newD, transpose_one, Matrix.one_mul, Matrix.mul_one, one_mulVec,
    add_comm y H] using (change Q 1 d H c hs y).symm

lemma theorem34_1 (hs : Qᵀ = Q) :
    (Q *ᵥ H + d = 0 → Center Q d H c) ∧ (Full Q d c → Center Q d H c → Q *ᵥ H + d = 0) := by
  have sub (y : ι → ℝ) :
      value Q d c (H - y) = quad Q y - 2 * ((Q *ᵥ H + d) ⬝ᵥ y) + value Q d c H := by
    rw [sub_eq_add_neg, shift Q d H c hs]
    simp [quad, mulVec_neg, sub_eq_add_neg]
    ring
  constructor
  · intro h y hy
    rw [sub, h, zero_dotProduct, mul_zero, sub_zero]
    simpa only [shift Q d H c hs, h, zero_dotProduct, mul_zero, add_zero] using hy
  intro full center
  apply full _ H
  intro x hx
  have hp : value Q d c (H + (x - H)) = 0 := by rwa [add_sub_cancel]
  have hm := center _ hp
  rw [shift Q d H c hs] at hp
  rw [sub] at hm
  linarith

lemma solvable : (∃ h, Q *ᵥ h + d = 0) ↔ d ∈ Set.range Q.mulVec := by
  constructor
  · rintro ⟨h, eq⟩
    exact ⟨-h, by rw [mulVec_neg, eq_neg_of_add_eq_zero_left eq, neg_neg]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨-h, by rw [mulVec_neg, neg_add_cancel]⟩

end Center

abbrev Curve := ℝ → ℝ → Prop

inductive Move : Curve → Curve → Prop
  | same {P R} (h : ∀ x y, P x y ↔ R x y) : Move P R
  | rotate (P : Curve) (t : ℝ) : Move P (fun x y ↦ P (X t x y) (Y t x y))
  | swap (P : Curve) : Move P (fun x y ↦ P y x)
  | flip (P : Curve) : Move P (fun x y ↦ P (-x) y)
  | translate (P : Curve) (u v : ℝ) : Move P (fun x y ↦ P (x - u) (y - v))
  | trans {P R S} : Move P R → Move R S → Move P S

def central (a b h : ℝ) : Curve := fun x y ↦ a * x ^ 2 + b * y ^ 2 = h
def linear (b u : ℝ) : Curve := fun x y ↦ b * y ^ 2 + 2 * u * x = 0
def diag (a b u v c : ℝ) : Curve :=
  fun x y ↦ a * x ^ 2 + b * y ^ 2 + 2 * u * x + 2 * v * y + c = 0

def Reduced (P : Curve) :=
  (∃ a b h, (a ≠ 0 ∨ b ≠ 0) ∧ Move P (central a b h)) ∨
    ∃ b u, b ≠ 0 ∧ u ≠ 0 ∧ Move P (linear b u)

lemma Reduced.back {P R : Curve} (h : Reduced R) (m : Move P R) : Reduced P := by
  rcases h with ⟨a, b, k, hk, r⟩ | ⟨b, u, hb, hu, r⟩
  · exact .inl ⟨a, b, k, hk, m.trans r⟩
  · exact .inr ⟨b, u, hb, hu, m.trans r⟩

/-- (34.4) и перенос вдоль оси без квадратичного члена. -/
lemma square (a u x : ℝ) (ha : a ≠ 0) :
    a * (x - u / a) ^ 2 + 2 * u * (x - u / a) = a * x ^ 2 - u ^ 2 / a := by
  field_simp
  ring

lemma remove_const (u k x : ℝ) (hu : u ≠ 0) :
    2 * u * (x - k / (2 * u)) + k = 2 * u * x := by
  field_simp
  ring

lemma rank_one (b u v c : ℝ) (hb : b ≠ 0) : Reduced (diag 0 b u v c) := by
  by_cases hu : u = 0
  · subst u
    refine .inl ⟨0, b, v ^ 2 / b - c, .inr hb,
      (Move.translate _ 0 (v / b)).trans (.same ?_)⟩
    intro x y
    unfold diag central
    constructor <;> intro h <;> linarith [square b v y hb]
  refine .inr ⟨b, u, hb, hu, (Move.translate _ ((c - v ^ 2 / b) / (2 * u)) (v / b)).trans
    (.same ?_)⟩
  intro x y
  unfold diag linear
  constructor <;> intro h <;> linarith [square b v y hb, remove_const u (c - v ^ 2 / b) x hu]

lemma reduce_diag (a b u v c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) : Reduced (diag a b u v c) := by
  by_cases ha : a = 0
  · subst a
    exact rank_one b u v c (hne.resolve_left (not_not.mpr rfl))
  by_cases hb : b = 0
  · subst b
    apply (rank_one a v u c ha).back
    refine (Move.swap _).trans (.same ?_)
    intro x y
    unfold diag
    constructor <;> intro h <;> linarith
  refine .inl ⟨a, b, u ^ 2 / a + v ^ 2 / b - c, hne,
    (Move.translate _ (u / a) (v / b)).trans (.same ?_)⟩
  intro x y
  unfold diag central
  constructor <;> intro h <;> linarith [square a u x ha, square b v y hb]

def equation (a b p u v c : ℝ) : Curve :=
  fun x y ↦ a * x ^ 2 + b * y ^ 2 + 2 * p * x * y + 2 * u * x + 2 * v * y + c = 0

/-- Поворот обратим. При исчезновении обоих квадратов форма тождественно нулевая. -/
lemma remains (a b p t l m : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ p ≠ 0)
    (h : ∀ x y, a * X t x y ^ 2 + b * Y t x y ^ 2 + 2 * p * X t x y * Y t x y =
      l * x ^ 2 + m * y ^ 2) : l ≠ 0 ∨ m ≠ 0 := by
  by_contra! hz
  have zero (x y : ℝ) : a * x ^ 2 + b * y ^ 2 + 2 * p * x * y = 0 := by
    simpa only [(Ticket33.inverse t x y).1, (Ticket33.inverse t x y).2, hz.1, hz.2,
      zero_mul, add_zero] using h (X (-t) x y) (Y (-t) x y)
  have ha : a = 0 := by simpa using zero 1 0
  have hb : b = 0 := by simpa using zero 0 1
  rcases hne with e | e | e
  · exact e ha
  · exact e hb
  · apply e
    linarith [zero 1 1]

theorem theorem34_2 (a b p u v c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ p ≠ 0) :
    Reduced (equation a b p u v c) := by
  obtain ⟨t, l, m, hm⟩ := Ticket33.plane a b p
  apply (reduce_diag l m (u * cos t + v * sin t) (v * cos t - u * sin t) c
    (remains a b p t l m hne hm)).back
  refine (Move.rotate _ t).trans (.same ?_)
  intro x y
  unfold equation diag
  rw [hm]
  unfold X Y
  constructor <;> intro h <;> linarith

/-- В таблице положительный вес k равен 1 / a². -/
lemma semiaxis (k : ℝ) (hk : 0 < k) : ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, k * x ^ 2 = x ^ 2 / a ^ 2 := by
  refine ⟨√(1 / k), Real.sqrt_pos.2 (by positivity), fun x ↦ ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  field_simp

inductive Kind : Curve → Prop
  | ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Kind (central a b 1)
  | hyperbola {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Kind (central a (-b) 1)
  | parabola {p : ℝ} (hp : 0 < p) : Kind (fun x y ↦ y ^ 2 = 2 * p * x)
  | parallels {a : ℝ} (ha : 0 < a) : Kind (fun x _ ↦ x ^ 2 = a ^ 2)
  | crossing {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Kind (central a (-b) 0)
  | line : Kind (fun x _ ↦ x ^ 2 = 0)
  | point : Kind (fun x y ↦ x = 0 ∧ y = 0)
  | empty : Kind (fun _ _ ↦ False)

def Classified (P : Curve) := ∃ R, Move P R ∧ Kind R

lemma Classified.back {P R : Curve} (h : Classified R) (m : Move P R) : Classified P := by
  obtain ⟨S, r, k⟩ := h
  exact ⟨S, m.trans r, k⟩

lemma swap (a b h : ℝ) : Move (central a b h) (central b a h) := by
  refine (Move.swap _).trans (.same ?_)
  intro x y
  simp only [central, add_comm]

lemma negate (a b h : ℝ) : Move (central a b h) (central (-a) (-b) (-h)) := by
  apply Move.same
  intro x y
  unfold central
  constructor <;> intro e <;> linarith

lemma scale (a b h : ℝ) (hh : h ≠ 0) : Move (central a b h) (central (a / h) (b / h) 1) := by
  apply Move.same
  intro x y
  unfold central
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hh, one_mul]

lemma vanishes (a x : ℝ) (ha : 0 < a) (h : a * x ^ 2 ≤ 0) : x = 0 := by
  by_contra hn
  exact (mul_pos ha (sq_pos_of_ne_zero hn)).not_ge h

lemma one_axis (a h : ℝ) (ha : a ≠ 0) : Classified (central a 0 h) := by
  have m : Move (central a 0 h) (fun x _ ↦ x ^ 2 = h / a) := by
    apply Move.same
    intro x y
    simp [central, eq_div_iff ha, mul_comm]
  apply Classified.back _ m
  rcases lt_trichotomy (h / a) 0 with neg | eq | pos
  · exact ⟨_, .same fun x _ ↦ iff_false_intro (ne_of_gt (neg.trans_le (sq_nonneg x))), .empty⟩
  · exact ⟨_, .same fun _ _ ↦ by rw [eq], .line⟩
  · exact ⟨_, .same fun _ _ ↦ by rw [Real.sq_sqrt pos.le], .parallels (Real.sqrt_pos.mpr pos)⟩

/-- Сумма положительных квадратов. -/
lemma positive (a b h : ℝ) (ha : 0 < a) (hb : 0 < b) : Classified (central a b h) := by
  rcases lt_trichotomy h 0 with neg | rfl | pos
  · refine ⟨_, .same ?_, .empty⟩
    intro x y
    exact iff_false_intro (ne_of_gt (neg.trans_le
      (add_nonneg (mul_nonneg ha.le (sq_nonneg x)) (mul_nonneg hb.le (sq_nonneg y)))))
  · refine ⟨_, .same ?_, .point⟩
    intro x y
    unfold central
    constructor
    · intro e
      exact ⟨vanishes a x ha (by linarith [mul_nonneg hb.le (sq_nonneg y)]),
        vanishes b y hb (by linarith [mul_nonneg ha.le (sq_nonneg x)])⟩
    · rintro ⟨rfl, rfl⟩
      simp
  exact ⟨_, scale a b h pos.ne', .ellipse (div_pos ha pos) (div_pos hb pos)⟩

lemma opposite (a b h : ℝ) (ha : 0 < a) (hb : b < 0) : Classified (central a b h) := by
  rcases lt_trichotomy h 0 with neg | rfl | pos
  · refine ⟨_, (scale a b h neg.ne).trans (swap _ _ _), ?_⟩
    simpa only [neg_neg] using Kind.hyperbola (div_pos_of_neg_of_neg hb neg)
      (neg_pos.mpr (div_neg_of_pos_of_neg ha neg))
  · refine ⟨_, .same (fun _ _ ↦ Iff.rfl), ?_⟩
    simpa only [neg_neg] using Kind.crossing ha (neg_pos.mpr hb)
  refine ⟨_, scale a b h pos.ne', ?_⟩
  simpa only [neg_neg] using Kind.hyperbola (div_pos ha pos)
    (neg_pos.mpr (div_neg_of_neg_of_pos hb pos))

lemma classify_central (a b h : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) : Classified (central a b h) := by
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · rcases lt_trichotomy b 0 with bn | rfl | bp
    · exact (positive _ _ _ (neg_pos.mpr hn) (neg_pos.mpr bn)).back (negate a b h)
    · exact one_axis a h hn.ne
    · exact (opposite b a h bp hn).back (swap a b h)
  · exact (one_axis b h (hne.resolve_left (not_not.mpr rfl))).back (swap 0 b h)
  rcases lt_trichotomy b 0 with bn | rfl | bp
  · exact opposite a b h hp bn
  · exact one_axis a h hp.ne'
  · exact positive a b h hp bp

lemma parabola (b u : ℝ) (hb : b ≠ 0) (hu : u ≠ 0) : Classified (linear b u) := by
  have m : Move (linear b u) (fun x y ↦ y ^ 2 = 2 * (-u / b) * x) := by
    apply Move.same
    intro x y
    unfold linear
    field_simp
    constructor <;> intro e <;> linarith
  rcases (div_ne_zero (neg_ne_zero.mpr hu) hb).lt_or_gt with hn | hp
  · refine ⟨_, m.trans ((Move.flip _).trans (.same ?_)), .parabola (neg_pos.mpr hn)⟩
    intro x y
    ring_nf
  exact ⟨_, m, .parabola hp⟩

/-- Разложение пары прямых и параллельных прямых из таблицы. -/
lemma lines (x y : ℝ) : x ^ 2 - y ^ 2 = 0 ↔ x = y ∨ x = -y := by
  rw [sq_sub_sq, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, or_comm]

lemma persistent (b u r s x y : ℝ) :
    b * (y + s) ^ 2 + 2 * u * (x + r) = 2 * u * x + (b * (y + s) ^ 2 + 2 * u * r) := by
  ring

theorem theorem34_3 (a b p u v c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ p ≠ 0) :
    Classified (equation a b p u v c) := by
  rcases theorem34_2 a b p u v c hne with ⟨l, m, k, hk, r⟩ | ⟨m, w, hm, hw, r⟩
  · exact (classify_central l m k hk).back r
  · exact (parabola m w hm hw).back r

#print axioms theorem34_1
#print axioms theorem34_2
#print axioms theorem34_3

end Geometry.Ticket34
