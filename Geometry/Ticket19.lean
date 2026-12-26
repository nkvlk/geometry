module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

-- Для #print axioms нужна также приватная лемма Mathlib о расстоянии.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 19. Невозможность деформации разноимённых базисов

Сборник, с. 40 (PDF 41). `H.toMatrix E` — матрица A_HE. Её j-й столбец
состоит из координат j-го вектора базиса E в базисе H.

* `change_reference` и `reference_iff` — независимость определения от H.
* `continuous_det` — непрерывность определителя по формуле с перестановками.
* `theorem19_1` — необходимое условие в матричной записи (19.1).
* `basis_family` — тот же вывод для семейства базисов.
-/

@[expose] public section

open Module Set Matrix

namespace Geometry.Ticket19

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

/-- Непрерывность нужна только на отрезке. Значения функции вне него произвольны. -/
def Entries (A : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc 0 1)

/-- Определение 19.1. В моменты 0 и 1 получаем координаты E и F.
Для всех t от 0 до 1 столбцы остаются базисом. -/
structure Deformation (H E F : Basis ι ℝ V) (A : ℝ → Matrix ι ι ℝ) : Prop where
  start : A 0 = H.toMatrix E
  finish : A 1 = H.toMatrix F
  regular : ∀ t ∈ Icc (0 : ℝ) 1, (A t).det ≠ 0
  entries : Entries A

/-- Определение одноимённости из билетов 17–18. -/
def SameOrientation (E F : Basis ι ℝ V) : Prop := 0 < (E.toMatrix F).det

/-! ## Смена вспомогательного базиса -/

/-- Матрицы прямого и обратного перехода в произведении дают единичную.
Их определители в произведении дают 1, значит, каждый ненулевой. -/
lemma transition_ne (H K : Basis ι ℝ V) : (H.toMatrix K).det ≠ 0 := by
  have eq := congrArg Matrix.det (H.toMatrix_mul_toMatrix_flip K)
  rw [Matrix.det_mul, Matrix.det_one] at eq
  intro zero
  rw [zero, zero_mul] at eq
  exact zero_ne_one eq

/-- Если K = HC, то матрица перехода от K к H есть C⁻¹. -/
lemma reverse_matrix (H K : Basis ι ℝ V) : K.toMatrix H = (H.toMatrix K)⁻¹ := by
  have unit := isUnit_iff_ne_zero.mpr (transition_ne H K)
  calc
    K.toMatrix H = (H.toMatrix K)⁻¹ * (H.toMatrix K * K.toMatrix H) :=
      (Matrix.nonsing_inv_mul_cancel_left _ _ unit).symm
    _ = _ := by rw [H.toMatrix_mul_toMatrix_flip, Matrix.mul_one]

omit [DecidableEq ι] in
/-- Каждый элемент D A(t) есть конечная сумма с постоянными коэффициентами. -/
lemma entries_mul {A : ℝ → Matrix ι ι ℝ} (h : Entries A) (D : Matrix ι ι ℝ) :
    Entries (fun t ↦ D * A t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (h k j)

/-- det(C⁻¹ A) = det A / det C. Умножаем на ненулевой det C. -/
lemma change_det (H K : Basis ι ℝ V) (M : Matrix ι ι ℝ) :
    (K.toMatrix H * M).det = M.det / (H.toMatrix K).det := by
  apply (eq_div_iff (transition_ne H K)).mpr
  rw [mul_comm, ← Matrix.det_mul, ← Matrix.mul_assoc,
    H.toMatrix_mul_toMatrix_flip, Matrix.one_mul]

variable {H E F : Basis ι ℝ V} {A : ℝ → Matrix ι ι ℝ}

/-- Все четыре условия (19.1) сохраняются при смене координат. -/
lemma change_reference (h : Deformation H E F A) (K : Basis ι ℝ V) :
    Deformation K E F (fun t ↦ K.toMatrix H * A t) where
  start := by rw [h.start, Basis.toMatrix_mul_toMatrix]
  finish := by rw [h.finish, Basis.toMatrix_mul_toMatrix]
  regular t ht := by
    rw [change_det]
    exact div_ne_zero (h.regular t ht) (transition_ne H K)
  entries := entries_mul h.entries _

theorem reference_iff (H K E F : Basis ι ℝ V) :
    (∃ A, Deformation H E F A) ↔ ∃ B, Deformation K E F B := by
  constructor
  · rintro ⟨A, h⟩
    exact ⟨_, change_reference h K⟩
  · rintro ⟨B, h⟩
    exact ⟨_, change_reference h H⟩

/-! ## Теорема 19.1 -/

/-- В Mathlib перестановка в формуле определителя действует на строки.
Раскладываем транспонированную матрицу, чтобы получить ровно aᵢ,σ₍ᵢ₎ из билета. -/
lemma continuous_det (h : Entries A) :
    ContinuousOn (fun t ↦ (A t).det) (Icc (0 : ℝ) 1) := by
  have expand (t : ℝ) : (A t).det = ∑ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A t i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp only [expand]
  apply continuousOn_finsetSum
  intro σ _
  apply continuousOn_const.mul
  exact continuousOn_finsetProd _ fun i _ ↦ h i (σ i)

/-- Начальный определитель положителен. Если конечный отрицателен,
то в некоторой внутренней точке отрезка определитель равен нулю. -/
lemma crossing_zero (h : Entries A) (start : A 0 = 1) (neg : (A 1).det < 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (A t).det = 0 := by
  have pos : 0 < (A 0).det := by rw [start, Matrix.det_one]; exact zero_lt_one
  exact intermediate_value_Ioo' zero_le_one (continuous_det h) ⟨neg, pos⟩

/-- В координатах относительно E имеем A(0) = I и A(1) = A_EF. -/
lemma from_identity (h : Deformation E E F A) : SameOrientation E F := by
  have start : A 0 = 1 := h.start.trans E.toMatrix_self
  unfold SameOrientation
  rw [← h.finish]
  by_contra! nonpos
  have neg := lt_of_le_of_ne nonpos (h.regular 1 (right_mem_Icc.mpr zero_le_one))
  obtain ⟨t, ht, zero⟩ := crossing_zero h.entries start neg
  exact h.regular t (Ioo_subset_Icc_self ht) zero

/-- Теорема 19.1. При наличии непрерывной деформации E и F одноимённы. -/
theorem theorem19_1 (h : Deformation H E F A) : SameOrientation E F :=
  from_identity (change_reference h E)

/-- Формулировка из заголовка билета. Для разноимённых базисов пути нет. -/
theorem no_path (H : Basis ι ℝ V) (neg : (E.toMatrix F).det < 0) :
    ¬ ∃ A, Deformation H E F A := by
  rintro ⟨A, h⟩
  exact neg.not_gt (theorem19_1 h)

/-- Если дано непосредственно семейство базисов Φ, обратимость следует
из того, что каждое Φ(t) — базис. Вне [0,1] можно продолжить семейство константой. -/
theorem basis_family (H : Basis ι ℝ V) (Φ : ℝ → Basis ι ℝ V)
    (start : Φ 0 = E) (finish : Φ 1 = F) (cont : Entries (fun t ↦ H.toMatrix (Φ t))) :
    SameOrientation E F := by
  apply theorem19_1 (H := H) (A := fun t ↦ H.toMatrix (Φ t))
  exact ⟨by rw [start], by rw [finish], fun t _ ↦ transition_ne H (Φ t), cont⟩

#print axioms reference_iff
#print axioms theorem19_1
#print axioms basis_family


end Geometry.Ticket19
