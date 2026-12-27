module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Билет 05. Свободные векторы (PDF 14–15).
P — координатная модель точек, в частности Fin m → ℝ при m = 2 или 3.
Направленный отрезок хранит обе точки. Свободный вектор — класс таких пар.
Связанный вектор с фиксированным началом кодируется концом.
-/

@[expose] public section
noncomputable section

open Set

namespace Geometry.Ticket05

variable {P : Type*} [AddCommGroup P]

/-- Конец отрезка XY после переноса начала из X в Q. -/
def move (X Q Y : P) := Q + (Y - X)

lemma identity (X Y : P) : move X X Y = Y := add_sub_cancel _ _

lemma compose (X Q R Y : P) : move Q R (move X Q Y) = move X R Y := by
  unfold move
  abel

def parallel (P : Type*) [AddCommGroup P] : Setoid (P × P) where
  r u v := move u.1 v.1 u.2 = v.2
  iseqv := by
    constructor
    · intro u
      exact identity _ _
    · intro u v e
      rw [← e, compose, identity]
    · intro u v w e f
      rw [← f, ← e, compose]

def Free (P : Type*) [AddCommGroup P] := Quotient (parallel P)

def vec (X Y : P) : Free P := Quotient.mk (parallel P) (X, Y)

lemma same (X Y W Z : P) : vec X Y = vec W Z ↔ move X W Y = Z :=
  Quotient.eq

/-- Выбор представителя. -/
def based (Q : P) : Free P ≃ P where
  toFun := Quotient.lift (fun u : P × P ↦ move u.1 Q u.2) (by
    intro u v h
    change move u.1 v.1 u.2 = v.2 at h
    rw [← h, compose])
  invFun := vec Q
  left_inv := by
    intro u
    induction u using Quotient.inductionOn with
    | _ s => exact ((same s.1 s.2 Q _).mpr rfl).symm
  right_inv := identity Q

lemma based_vec (Q X Y : P) : based Q (vec X Y) = move X Q Y := rfl

theorem theorem5_1 (Q : P) (v : Free P) : ∃! Y : P, vec Q Y = v := by
  refine ⟨based Q v, (based Q).symm_apply_apply v, ?_⟩
  intro Y h
  rw [← h, based_vec, identity]

lemma relocate (Q R : P) (v : Free P) : based R v = move Q R (based Q v) := by
  induction v using Quotient.inductionOn with
  | _ s => exact (compose s.1 Q R s.2).symm

instance : AddCommGroup (Free P) := (based (0 : P)).addCommGroup

/-- Координаты класса при начальной точке 0. -/
def displacement : Free P ≃+ P := (based (0 : P)).addEquiv

lemma delta (X Y : P) : displacement (vec X Y) = Y - X := by
  change move X 0 Y = _
  rw [move, zero_add]

lemma delta_based (Q : P) (u : Free P) : based Q u - Q = displacement u := by
  have h : vec Q (based Q u) = u := (based Q).symm_apply_apply u
  exact (delta Q _).symm.trans (congrArg displacement h)

section Operations

variable [Module ℝ P]

instance : Module ℝ (Free P) := (displacement (P := P)).module ℝ

lemma delta_scale (t : ℝ) (u : Free P) :
    displacement (t • u) = t • displacement u :=
  map_smul ((displacement (P := P)).linearEquiv ℝ) t u

/-- Конец связанной комбинации с началом Q. -/
def combine (Q Y Z : P) (t : ℝ) := Q + ((Y - Q) + t • (Z - Q))

lemma translate_linear (Q R Y Z : P) (t : ℝ) :
    move Q R (combine Q Y Z t) = combine R (move Q R Y) (move Q R Z) t := by
  simp [move, combine]

/-- (5.2) Одни и те же операции при любом выборе Q. -/
lemma operations (Q : P) (u v : Free P) (t : ℝ) :
    vec Q (combine Q (based Q u) (based Q v) t) = u + t • v := by
  apply displacement.injective
  rw [delta, combine, add_sub_cancel_left, delta_based, delta_based, map_add, delta_scale]

lemma independent (Q R : P) (u v : Free P) (t : ℝ) :
    vec Q (combine Q (based Q u) (based Q v) t) =
      vec R (combine R (based R u) (based R v) t) := by
  rw [same, translate_linear, ← relocate, ← relocate]

end Operations

/-- Диагональ параллелограмма. Вырожденные тройки допускаются. -/
lemma triangle (X Y Z : P) : vec X Y + vec Y Z = vec X Z := by
  apply displacement.injective
  rw [map_add, delta, delta, delta]
  abel

lemma diagonal (X Y Z : P) : X + ((Y - X) + (move Y X Z - X)) = Z := by
  unfold move
  abel

theorem theorem5_2 :
    (∀ (X : P) (v : Free P), ∃! Y : P, vec X Y = v) ∧
    (∀ X Y Z : P, vec X Y + vec Y Z = vec X Z) :=
  ⟨theorem5_1, triangle⟩

/-- Действие свободных векторов на точках. Структура локальна, поскольку
у координатной модели P есть и обычное действие на себе. -/
@[instance_reducible] def affine (P : Type*) [AddCommGroup P] : AddTorsor (Free P) P where
  vadd u X := based X u
  vsub Y X := vec X Y
  zero_vadd X := by
    change based X 0 = X
    exact sub_eq_zero.mp ((delta_based X 0).trans (map_zero displacement))
  add_vadd u v X := by
    change based X (u + v) = based (based X v) u
    apply (based X).symm.injective
    rw [Equiv.symm_apply_apply]
    change u + v = vec X (based (based X v) u)
    rw [← triangle X (based X v)]
    have eq (Y : P) (w : Free P) : vec Y (based Y w) = w := (based Y).symm_apply_apply w
    rw [eq, eq, add_comm]
  vsub_vadd' Y X := identity X Y
  vadd_vsub' u X := (based X).symm_apply_apply u

lemma radius (O X Y : P) : vec X Y = vec O Y - vec O X :=
  eq_sub_of_add_eq (by rw [add_comm, triangle])

lemma zero_segment (X : P) : vec X X = 0 := by
  rw [radius X X X, sub_self]

lemma opposite (X Y : P) : vec Y X = -vec X Y :=
  eq_neg_of_add_eq_zero_left (by rw [triangle, zero_segment])

#print axioms theorem5_1
#print axioms independent
#print axioms theorem5_2
#print axioms affine
#print axioms radius

end Geometry.Ticket05
