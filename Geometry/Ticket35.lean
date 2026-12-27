module

public import Geometry.Ticket34
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 35. Пятнадцать типов поверхностей (PDF 73–75).
После выбора базиса из билета 33 разрешены только движения и равносильные
преобразования уравнений. Веса положительных квадратов см. Ticket34.semiaxis.
-/

@[expose] public section
noncomputable section

open Real Module Geometry.Ticket32 Geometry.Ticket33

namespace Geometry.Ticket35

abbrev Surface := ℝ → ℝ → ℝ → Prop

def cylinder (P : Ticket34.Curve) : Surface := fun x y _ ↦ P x y

inductive Move : Surface → Surface → Prop
  | same {P R} (h : ∀ x y z, P x y z ↔ R x y z) : Move P R
  | xy (P : Surface) : Move P (fun x y z ↦ P y x z)
  | yz (P : Surface) : Move P (fun x y z ↦ P x z y)
  | xz (P : Surface) : Move P (fun x y z ↦ P z y x)
  | flip (P : Surface) : Move P (fun x y z ↦ P x y (-z))
  | rotate (P : Surface) (t : ℝ) : Move P (fun x y z ↦ P x (X t y z) (Y t y z))
  | shift (P : Surface) (u v w : ℝ) : Move P (fun x y z ↦ P (x - u) (y - v) (z - w))
  | lift {P R} : Ticket34.Move P R → Move (cylinder P) (cylinder R)
  | trans {P R S} : Move P R → Move R S → Move P S

def central (a b c h : ℝ) : Surface := fun x y z ↦ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = h
def linear (a b w : ℝ) : Surface := fun x y z ↦ a * x ^ 2 + b * y ^ 2 + 2 * w * z = 0
def diag (a b c u v w k : ℝ) : Surface := fun x y z ↦
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * u * x + 2 * v * y + 2 * w * z + k = 0

def Reduced (P : Surface) :=
  (∃ a b c h, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ Move P (central a b c h)) ∨
    ∃ a b w, a ≠ 0 ∧ w ≠ 0 ∧ Move P (linear a b w)

lemma Reduced.back {P R : Surface} (h : Reduced R) (m : Move P R) : Reduced P := by
  rcases h with ⟨a, b, c, k, hk, r⟩ | ⟨a, b, w, ha, hw, r⟩
  · exact .inl ⟨a, b, c, k, hk, m.trans r⟩
  · exact .inr ⟨a, b, w, ha, hw, m.trans r⟩

/-- В двумерном ядре последний единичный вектор направлен вдоль (v,w).
Первый столбец поворота перпендикулярен ему. -/
lemma align (v w : ℝ) (hne : v ≠ 0 ∨ w ≠ 0) :
    ∃ t r : ℝ, 0 < r ∧ ∀ y z : ℝ, v * X t y z + w * Y t y z = r * z := by
  obtain ⟨t, h, k⟩ := polar w (-v)
  let r := √(w ^ 2 + (-v) ^ 2)
  have hr : 0 < r := by
    apply sqrt_pos.mpr
    rcases hne with hv | hw
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (neg_ne_zero.mpr hv))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hw) (sq_nonneg _)
  have hv : v = -(r * sin t) := neg_eq_iff_eq_neg.mp k
  have hw : w = r * cos t := h
  refine ⟨t, r, hr, fun y z ↦ ?_⟩
  unfold X Y
  rw [hv, hw]
  linear_combination r * z * cos_sq_add_sin_sq t

lemma rank_one (a u v w k : ℝ) (ha : a ≠ 0) : Reduced (diag a 0 0 u v w k) := by
  by_cases hn : v ≠ 0 ∨ w ≠ 0
  · obtain ⟨t, r, hr, ht⟩ := align v w hn
    refine .inr ⟨a, 0, r, ha, hr.ne', (Move.rotate _ t).trans
      ((Move.shift _ (u / a) 0 ((k - u ^ 2 / a) / (2 * r))).trans (.same ?_))⟩
    intro x y z
    unfold diag linear
    constructor <;> intro e <;> linarith [Ticket34.square a u x ha,
      ht (y - 0) (z - (k - u ^ 2 / a) / (2 * r)), Ticket34.remove_const r (k - u ^ 2 / a) z hr.ne']
  push Not at hn
  obtain ⟨rfl, rfl⟩ := hn
  refine .inl ⟨a, 0, 0, u ^ 2 / a - k, .inl ha, (Move.shift _ (u / a) 0 0).trans (.same ?_)⟩
  intro x y z
  unfold diag central
  constructor <;> intro e <;> linarith [Ticket34.square a u x ha]

lemma rank_two (a b u v w k : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Reduced (diag a b 0 u v w k) := by
  let s := k - u ^ 2 / a - v ^ 2 / b
  by_cases hw : w = 0
  · subst w
    refine .inl ⟨a, b, 0, -s, .inl ha, (Move.shift _ (u / a) (v / b) 0).trans (.same ?_)⟩
    intro x y z
    unfold diag central s
    constructor <;> intro e <;> linarith [Ticket34.square a u x ha, Ticket34.square b v y hb]
  refine .inr ⟨a, b, w, ha, hw, (Move.shift _ (u / a) (v / b) (s / (2 * w))).trans (.same ?_)⟩
  intro x y z
  unfold diag linear s
  constructor <;> intro e <;> linarith [Ticket34.square a u x ha, Ticket34.square b v y hb,
    Ticket34.remove_const w (k - u ^ 2 / a - v ^ 2 / b) z hw]

lemma ordered (a b c u v w k : ℝ) (ha : a ≠ 0) : Reduced (diag a b c u v w k) := by
  by_cases hb : b = 0
  · subst b
    by_cases hc : c = 0
    · subst c
      exact rank_one a u v w k ha
    apply (rank_two a c u w v k ha hc).back
    refine (Move.yz _).trans (.same ?_)
    intro x y z
    unfold diag
    constructor <;> intro e <;> linarith
  by_cases hc : c = 0
  · subst c
    exact rank_two a b u v w k ha hb
  refine .inl ⟨a, b, c, u ^ 2 / a + v ^ 2 / b + w ^ 2 / c - k, .inl ha,
    (Move.shift _ (u / a) (v / b) (w / c)).trans (.same ?_)⟩
  intro x y z
  unfold diag central
  constructor <;> intro e <;> linarith [Ticket34.square a u x ha, Ticket34.square b v y hb,
    Ticket34.square c w z hc]

lemma reduce_diag (a b c u v w k : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Reduced (diag a b c u v w k) := by
  rcases hne with ha | hb | hc
  · exact ordered a b c u v w k ha
  · apply (ordered b a c v u w k hb).back
    refine (Move.xy _).trans (.same ?_)
    intro x y z
    unfold diag
    constructor <;> intro e <;> linarith
  · apply (ordered c b a w v u k hc).back
    refine (Move.xz _).trans (.same ?_)
    intro x y z
    unfold diag
    constructor <;> intro e <;> linarith

/-- Координаты после выбора ортонормированного базиса и поворота (33.3). -/
def coord (e : Basis (Fin 3) ℝ E) (t x y z : ℝ) :=
  x • e 0 + X t y z • e 1 + Y t y z • e 2

lemma covers (e : Basis (Fin 3) ℝ E) (t : ℝ) (u : E) :
    ∃ x y z, coord e t x y z = u := by
  let v := e.repr u
  refine ⟨v 0, X (-t) (v 1) (v 2), Y (-t) (v 1) (v 2), ?_⟩
  rw [coord, (Ticket33.inverse t _ _).1, (Ticket33.inverse t _ _).2]
  have h := e.sum_repr u
  rw [Fin.sum_univ_three] at h
  exact h

variable (Q : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (k : ℝ)

def equation (e : Basis (Fin 3) ℝ E) (t : ℝ) : Surface :=
  fun x y z ↦ Ticket31.value Q d k (coord e t x y z).ofLp = 0

lemma nonzero (hs : Q.transpose = Q) (hn : Q ≠ 0) : ∃ u : E, q Q u ≠ 0 := by
  by_contra! h
  apply Ticket31.top_ne Q hs hn
  apply MvPolynomial.funext
  intro v
  rw [Ticket31.eval_top, map_zero]
  exact h (WithLp.toLp 2 v)

lemma dots (e : Basis (Fin 3) ℝ E) (t x y z : ℝ) :
    d ⬝ᵥ (coord e t x y z).ofLp = x * (d ⬝ᵥ (e 0).ofLp) +
      X t y z * (d ⬝ᵥ (e 1).ofLp) + Y t y z * (d ⬝ᵥ (e 2).ofLp) := by
  change d ⬝ᵥ (x • (e 0).ofLp + X t y z • (e 1).ofLp + Y t y z • (e 2).ofLp) = _
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul]
  rfl

theorem theorem35_1 (hs : Q.transpose = Q) (hn : Q ≠ 0) :
    ∃ e : Basis (Fin 3) ℝ E, Orthonormal ℝ e ∧ ∃ t, Reduced (equation Q d k e t) := by
  obtain ⟨e, he, t, a, b, c, form⟩ := theorem33_1 Q hs
  have nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    obtain ⟨u, hu⟩ := nonzero Q hs hn
    obtain ⟨x, y, z, rfl⟩ := covers e t u
    by_contra! h
    exact hu (by rw [coord, form, h.1, h.2.1, h.2.2]; ring)
  let l (i : Fin 3) := d ⬝ᵥ (e i).ofLp
  refine ⟨e, he, t, (reduce_diag a b c (l 0) (l 1 * cos t + l 2 * sin t)
    (l 2 * cos t - l 1 * sin t) k nz).back (.same ?_)⟩
  intro x y z
  have h : q Q (coord e t x y z) = _ := form x y z
  unfold q at h
  unfold equation Ticket31.value diag l
  rw [h, dots]
  unfold X Y
  constructor <;> intro eq <;> linarith

/-- Первые семь строк таблицы и восемь цилиндров над типами билета 34.
В частности, цилиндр над точкой есть прямая, над пустым множеством пуст. -/
def graph (a b : ℝ) : Surface := fun x y z ↦ a * x ^ 2 + b * y ^ 2 = 2 * z

inductive Kind : Surface → Prop
  | ellipsoid {a b c} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Kind (central a b c 1)
  | oneSheet {a b c} (ha : 0 < a) (hb : 0 < b) (hc : c < 0) : Kind (central a b c 1)
  | twoSheets {a b c} (ha : 0 < a) (hb : b < 0) (hc : c < 0) : Kind (central a b c 1)
  | elliptic {a b} (ha : 0 < a) (hb : 0 < b) : Kind (graph a b)
  | hyperbolic {a b} (ha : 0 < a) (hb : b < 0) : Kind (graph a b)
  | cone {a b c} (ha : 0 < a) (hb : 0 < b) (hc : c < 0) : Kind (central a b c 0)
  | point : Kind (fun x y z ↦ x = 0 ∧ y = 0 ∧ z = 0)
  | free {P} : Ticket34.Kind P → Kind (cylinder P)

def Classified (P : Surface) := ∃ R, Move P R ∧ Kind R

lemma Classified.back {P R : Surface} (h : Classified R) (m : Move P R) : Classified P := by
  obtain ⟨S, r, k⟩ := h
  exact ⟨S, m.trans r, k⟩

lemma free {P : Ticket34.Curve} (h : Ticket34.Classified P) : Classified (cylinder P) := by
  obtain ⟨R, m, k⟩ := h
  exact ⟨_, .lift m, .free k⟩

lemma permXY (a b c h : ℝ) : Move (central a b c h) (central b a c h) := by
  refine (Move.xy _).trans (.same ?_)
  intro x y z
  unfold central
  rw [add_comm (a * y ^ 2)]

lemma permYZ (a b c h : ℝ) : Move (central a b c h) (central a c b h) := by
  refine (Move.yz _).trans (.same ?_)
  intro x y z
  unfold central
  rw [add_right_comm]

lemma permXZ (a b c h : ℝ) : Move (central a b c h) (central c b a h) :=
  (permXY _ _ _ _).trans ((permYZ _ _ _ _).trans (permXY _ _ _ _))

lemma negate (a b c : ℝ) : Move (central a b c 0) (central (-a) (-b) (-c) 0) := by
  apply Move.same
  intro x y z
  unfold central
  constructor <;> intro e <;> linarith

lemma origin (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Classified (central a b c 0) := by
  refine ⟨_, .same ?_, .point⟩
  intro x y z
  unfold central
  constructor
  · intro h
    have hx := mul_nonneg ha.le (sq_nonneg x)
    have hy := mul_nonneg hb.le (sq_nonneg y)
    have hz := mul_nonneg hc.le (sq_nonneg z)
    exact ⟨Ticket34.vanishes a x ha (by linarith), Ticket34.vanishes b y hb (by linarith),
      Ticket34.vanishes c z hc (by linarith)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- Коэффициенты уже упорядочены по знаку, правая часть равна 0 или 1. -/
lemma sorted (a b c h : ℝ) (hh : h = 0 ∨ h = 1) (ha : 0 < a)
    (hb : b ≠ 0) (hc : c ≠ 0) (order : 0 < c → 0 < b) : Classified (central a b c h) := by
  rcases hc.lt_or_gt with cn | cp
  · rcases hb.lt_or_gt with bn | bp
    · rcases hh with rfl | rfl
      · exact ⟨_, (negate a b c).trans (permXZ _ _ _ _),
          .cone (neg_pos.mpr cn) (neg_pos.mpr bn) (neg_neg_of_pos ha)⟩
      · exact ⟨_, .same fun _ _ _ ↦ Iff.rfl, .twoSheets ha bn cn⟩
    rcases hh with rfl | rfl
    · exact ⟨_, .same fun _ _ _ ↦ Iff.rfl, .cone ha bp cn⟩
    · exact ⟨_, .same fun _ _ _ ↦ Iff.rfl, .oneSheet ha bp cn⟩
  rcases hh with rfl | rfl
  · exact origin a b c ha (order cp) cp
  · exact ⟨_, .same fun _ _ _ ↦ Iff.rfl, .ellipsoid ha (order cp) cp⟩

lemma first_pos (a b c h : ℝ) (hh : h = 0 ∨ h = 1) (ha : 0 < a)
    (hb : b ≠ 0) (hc : c ≠ 0) : Classified (central a b c h) := by
  by_cases hp : 0 < b
  · exact sorted a b c h hh ha hb hc (fun _ ↦ hp)
  exact (sorted a c b h hh ha hc hb (fun h ↦ (hp h).elim)).back (permYZ _ _ _ _)

lemma full_rank (a b c h : ℝ) (hh : h = 0 ∨ h = 1) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) : Classified (central a b c h) := by
  rcases ha.lt_or_gt with an | ap
  · rcases hb.lt_or_gt with bn | bp
    · rcases hc.lt_or_gt with cn | cp
      · rcases hh with rfl | rfl
        · exact (origin _ _ _ (neg_pos.mpr an) (neg_pos.mpr bn) (neg_pos.mpr cn)).back
            (negate a b c)
        refine ⟨_, .same ?_, .free .empty⟩
        intro x y z
        apply iff_false_intro
        unfold central
        linarith [mul_nonpos_of_nonpos_of_nonneg an.le (sq_nonneg x),
          mul_nonpos_of_nonpos_of_nonneg bn.le (sq_nonneg y),
          mul_nonpos_of_nonpos_of_nonneg cn.le (sq_nonneg z)]
      exact (first_pos c b a h hh cp hb ha).back (permXZ _ _ _ _)
    exact (first_pos b a c h hh bp ha hc).back (permXY _ _ _ _)
  exact first_pos a b c h hh ap hb hc

lemma missing (a b h : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) : Classified (central a b 0 h) := by
  apply (free (Ticket34.classify_central a b h hne)).back
  exact .same fun x y z ↦ by simp [central, cylinder, Ticket34.central]

lemma classify_central (a b c h : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Classified (central a b c h) := by
  by_cases ha : a = 0
  · subst a
    exact (missing c b h ((hne.resolve_left (not_not.mpr rfl)).symm)).back (permXZ _ _ _ _)
  by_cases hb : b = 0
  · subst b
    exact (missing a c h (.inl ha)).back (permYZ _ _ _ _)
  by_cases hc : c = 0
  · subst c
    exact missing a b h (.inl ha)
  by_cases hh : h = 0
  · exact full_rank _ _ _ _ (.inl hh) ha hb hc
  apply (full_rank (a / h) (b / h) (c / h) 1 (.inr rfl)
    (div_ne_zero ha hh) (div_ne_zero hb hh) (div_ne_zero hc hh)).back
  apply Move.same
  intro x y z
  unfold central
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
    div_eq_iff hh, one_mul]

lemma classify_graph (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : Classified (graph a b) := by
  rcases ha.lt_or_gt with an | ap
  · rcases hb.lt_or_gt with bn | bp
    · refine ⟨_, (Move.flip _).trans (.same ?_), .elliptic (neg_pos.mpr an) (neg_pos.mpr bn)⟩
      intro x y z
      unfold graph
      constructor <;> intro e <;> linarith
    refine ⟨_, (Move.xy _).trans (.same ?_), .hyperbolic bp an⟩
    intro x y z
    unfold graph
    rw [add_comm]
  rcases hb.lt_or_gt with bn | bp
  · exact ⟨_, .same fun _ _ _ ↦ Iff.rfl, .hyperbolic ap bn⟩
  · exact ⟨_, .same fun _ _ _ ↦ Iff.rfl, .elliptic ap bp⟩

lemma classify_linear (a b w : ℝ) (ha : a ≠ 0) (hw : w ≠ 0) : Classified (linear a b w) := by
  by_cases hb : b = 0
  · subst b
    apply (free (Ticket34.parabola a w ha hw)).back
    refine (Move.xz _).trans ((Move.yz _).trans (.same ?_))
    intro x y z
    simp [linear, cylinder, Ticket34.linear]
  apply (classify_graph (-a / w) (-b / w) (div_ne_zero (neg_ne_zero.mpr ha) hw)
    (div_ne_zero (neg_ne_zero.mpr hb) hw)).back
  apply Move.same
  intro x y z
  unfold linear graph
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
  constructor <;> intro e <;> linarith

theorem theorem35_2 (hs : Q.transpose = Q) (hn : Q ≠ 0) :
    ∃ e : Basis (Fin 3) ℝ E, Orthonormal ℝ e ∧ ∃ t, Classified (equation Q d k e t) := by
  obtain ⟨e, he, t, r⟩ := theorem35_1 Q d k hs hn
  refine ⟨e, he, t, ?_⟩
  rcases r with ⟨a, b, c, h, hne, m⟩ | ⟨a, b, w, ha, hw, m⟩
  · exact (classify_central a b c h hne).back m
  · exact (classify_linear a b w ha hw).back m

#print axioms theorem35_1
#print axioms theorem35_2

end Geometry.Ticket35
