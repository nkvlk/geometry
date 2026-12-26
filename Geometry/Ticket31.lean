module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Matrix.Block
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

set_option linter.style.header false

/-!
# Билет 31. Независимость степени уравнения квадрики от выбора ДСК

Сборник, с. 63–64 (PDF 64–65). Индексы координат образуют конечный тип ι.
Сначала вычисляем действие блочных матриц на столбец (x, t). Затем
проверяем полную степень уравнения в кольце многочленов над ℝ.
-/

@[expose] public section

noncomputable section

open Matrix MvPolynomial

namespace Geometry.Ticket31

variable {ι : Type*} [Fintype ι] (Q A : Matrix ι ι ℝ) (d b : ι → ℝ) (c : ℝ)

/-- Квадратичная часть и значение всего уравнения (31.3). -/
def quad (x : ι → ℝ) := x ⬝ᵥ Q *ᵥ x

def value (x : ι → ℝ) := quad Q x + 2 * (d ⬝ᵥ x) + c

omit [Fintype ι] in
lemma symmetrize_symm :
    ((1 / 2 : ℝ) • (Q + Qᵀ))ᵀ = (1 / 2 : ℝ) • (Q + Qᵀ) := by
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

lemma symmetrize (x : ι → ℝ) :
    quad ((1 / 2 : ℝ) • (Q + Qᵀ)) x = quad Q x := by
  simp only [quad, smul_mulVec, add_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_add, dotProduct_transpose_mulVec]
  ring

lemma symmetry (h : Qᵀ = Q) (x y : ι → ℝ) :
    x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
  simpa only [h] using dotProduct_transpose_mulVec Q x y

/-- Последняя координата однородного столбца. Для точки она равна 1. -/
def column (x : ι → ℝ) (t : ℝ) : ι ⊕ Unit → ℝ := Sum.elim x (fun _ ↦ t)

def M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fromBlocks Q (of fun i _ ↦ d i) (of fun _ j ↦ d j) (of fun _ _ ↦ c)

def T : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fromBlocks A (of fun i _ ↦ b i) 0 (of fun _ _ ↦ 1)

lemma M_apply (x : ι → ℝ) (t : ℝ) :
    M Q d c *ᵥ column x t = column (Q *ᵥ x + t • d) (d ⬝ᵥ x + c * t) := by
  ext i
  cases i <;> simp [M, column, mulVec, dotProduct, mul_comm]

lemma T_apply (x : ι → ℝ) (t : ℝ) :
    T A b *ᵥ column x t = column (A *ᵥ x + t • b) t := by
  ext i
  cases i <;> simp [T, column, mulVec, dotProduct, mul_comm]

lemma transpose_T_apply (x : ι → ℝ) (t : ℝ) :
    (T A b)ᵀ *ᵥ column x t = column (Aᵀ *ᵥ x) (b ⬝ᵥ x + t) := by
  ext i
  cases i <;> simp [T, column, mulVec, dotProduct]

lemma homogeneous_value (x : ι → ℝ) :
    quad (M Q d c) (column x 1) = value Q d c x := by
  rw [quad, M_apply, one_smul, column, column, sumElim_dotProduct_sumElim, dotProduct_add,
    dotProduct_comm x d]
  simp [value, quad, dotProduct]
  ring

/-- Новые коэффициенты (31.6). -/
def newQ := Aᵀ * Q * A

def newD := Aᵀ *ᵥ (Q *ᵥ b + d)

lemma blocks (h : Qᵀ = Q) :
    (T A b)ᵀ * M Q d c * T A b = M (newQ Q A) (newD Q A d b) (value Q d c b) := by
  rw [Matrix.ext_iff_mulVec]
  intro u
  have hu : u = column (u ∘ Sum.inl) (u (.inr ())) := by
    ext k
    cases k <;> rfl
  rw [hu]
  generalize u ∘ Sum.inl = x
  generalize u (.inr ()) = t
  rw [← mulVec_mulVec, ← mulVec_mulVec, T_apply, M_apply, transpose_T_apply, M_apply]
  congr 1
  · simp only [newQ, newD, ← mulVec_mulVec, mulVec_add, mulVec_smul, smul_add, add_assoc]
  · rw [newD, dotProduct_comm (Aᵀ *ᵥ _) x, dotProduct_transpose_mulVec]
    simp only [value, quad, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
      add_dotProduct, smul_eq_mul]
    rw [symmetry Q h b (A *ᵥ x), dotProduct_comm b d, dotProduct_comm (Q *ᵥ b)]
    ring

/-- Подстановка в однородных координатах (31.5). -/
lemma change (h : Qᵀ = Q) (x : ι → ℝ) :
    value (newQ Q A) (newD Q A d b) (value Q d c b) x = value Q d c (A *ᵥ x + b) := by
  rw [← homogeneous_value, ← blocks Q A d b c h, quad, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, dotProduct_comm, T_apply, one_smul]
  exact homogeneous_value Q d c _

lemma newQ_symm (h : Qᵀ = Q) : (newQ Q A)ᵀ = newQ Q A := by
  simp only [newQ, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

lemma newQ_ne [DecidableEq ι] (hne : Q ≠ 0) (ho : A * Aᵀ = 1) : newQ Q A ≠ 0 := by
  intro hz
  have back : A * newQ Q A * Aᵀ = Q := by
    rw [newQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ho, one_mul, Matrix.mul_assoc, ho,
      Matrix.mul_one]
  rw [hz, Matrix.mul_zero, Matrix.zero_mul] at back
  exact hne back.symm

def topPoly := ∑ i, ∑ j, C (Q i j) * (X i * X j)

def linPoly := ∑ i, C (2 * d i) * X i

def poly := topPoly Q + (linPoly d + C c)

lemma eval_top (x : ι → ℝ) : eval x (topPoly Q) = quad Q x := by
  simp only [topPoly, quad, dotProduct, mulVec, Finset.mul_sum, map_sum, map_mul, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma eval_poly (x : ι → ℝ) : eval x (poly Q d c) = value Q d c x := by
  simp [poly, eval_top, value, linPoly, dotProduct, Finset.mul_sum, mul_assoc, add_assoc]

/-- Нулевой многочлен зануляется на eᵢ и eᵢ + eⱼ. Вторая подстановка
выделяет сумму симметричных коэффициентов, равную 2Qᵢⱼ. -/
lemma top_ne (h : Qᵀ = Q) (hne : Q ≠ 0) : topPoly Q ≠ 0 := by
  classical
  intro hz
  have zero (x : ι → ℝ) : quad Q x = 0 := by rw [← eval_top, hz, map_zero]
  let e (i : ι) : ι → ℝ := Pi.single i 1
  apply hne
  ext i j
  have mixed := zero (e i + e j)
  rw [quad, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    symmetry Q h (e j) (e i)] at mixed
  have off : e i ⬝ᵥ Q *ᵥ e j = Q i j := by simp [e, single_dotProduct]
  rw [off, ← quad, ← quad, zero, zero] at mixed
  simp only [Matrix.zero_apply]
  linarith

lemma degree_two (h : Qᵀ = Q) (hne : Q ≠ 0) : (poly Q d c).totalDegree = 2 := by
  have hh : (topPoly Q).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ IsHomogeneous.sum _ _ _ fun j _ ↦
      ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)).C_mul _
  have hl : (linPoly d).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X ℝ i).C_mul _
  have ht := hh.totalDegree (top_ne Q h hne)
  have lower : (linPoly d + C c).totalDegree < (topPoly Q).totalDegree := by
    rw [ht]
    exact lt_of_le_of_lt (totalDegree_add _ _) (max_lt
      (lt_of_le_of_lt hl.totalDegree_le (by decide)) (by simp))
  exact (totalDegree_add_eq_left_of_totalDegree_lt lower).trans ht

/-- Подставляем в каждую переменную соответствующую координату Ax + b. -/
def affine (i : ι) : MvPolynomial ι ℝ := (∑ j, C (A i j) * X j) + C (b i)

lemma substitute (h : Qᵀ = Q) :
    aeval (affine A b) (poly Q d c) =
      poly (newQ Q A) (newD Q A d b) (value Q d c b) := by
  apply MvPolynomial.funext
  intro x
  have he : (fun i ↦ eval x (affine A b i)) = A *ᵥ x + b := by
    ext i
    simp [affine, mulVec, dotProduct]
  rw [← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval, aeval_eq_eval, he, eval_poly,
    eval_poly, change Q A d b c h]

/-- Теорема 31.1. Полная степень после подстановки равна ровно двум. -/
theorem theorem31_1 [DecidableEq ι] (h : Qᵀ = Q) (hne : Q ≠ 0) (ho : A * Aᵀ = 1) :
    (aeval (affine A b) (poly Q d c)).totalDegree = 2 := by
  rw [substitute Q A d b c h]
  exact degree_two _ _ _ (newQ_symm Q A h) (newQ_ne Q A hne ho)

/-- (31.1). На плоскости попарно объединяем недиагональные слагаемые. -/
lemma plane (P : Matrix (Fin 2) (Fin 2) ℝ) (h : Pᵀ = P) (l : Fin 2 → ℝ) (x y : ℝ) :
    value P l c ![x, y] = P 0 0 * x ^ 2 + 2 * P 0 1 * x * y + P 1 1 * y ^ 2 +
      2 * l 0 * x + 2 * l 1 * y + c := by
  have hs (i j) : P j i = P i j := congrArg (fun N ↦ N i j) h
  simp [value, quad, mulVec, dotProduct, Fin.sum_univ_succ, hs 0 1]
  ring

/-- (31.2). В пространстве возникают три пары слагаемых. -/
lemma space (P : Matrix (Fin 3) (Fin 3) ℝ) (h : Pᵀ = P) (l : Fin 3 → ℝ) (x y z : ℝ) :
    value P l c ![x, y, z] = P 0 0 * x ^ 2 + P 1 1 * y ^ 2 + P 2 2 * z ^ 2 +
      2 * P 0 1 * x * y + 2 * P 0 2 * x * z + 2 * P 1 2 * y * z +
      2 * l 0 * x + 2 * l 1 * y + 2 * l 2 * z + c := by
  have hs (i j) : P j i = P i j := congrArg (fun N ↦ N i j) h
  simp [value, quad, mulVec, dotProduct, Fin.sum_univ_succ, hs 0 1, hs 0 2, hs 1 2]
  ring

/-- Одинаковая прямая может задаваться уравнениями разных степеней. -/
lemma same_line : {x : Fin 2 → ℝ | x 0 ^ 2 = 0} = {x | x 0 = 0} := by
  ext x
  simp

/-- Вещественное множество точек квадрики может быть пустым. -/
lemma empty_quadric : {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 + 1 = 0} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

#print axioms blocks
#print axioms substitute
#print axioms theorem31_1

end Geometry.Ticket31
