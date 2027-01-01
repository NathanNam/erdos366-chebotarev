import SK381End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset
variable {N : ℕ} {A : Type} [CommRing A]
set_option maxHeartbeats 4800000

def gain407 (n : ℕ) (D c x : A) := (1-D)*x*poly335 n c x
def unitStep407 (n : ℕ) (D c x : A) := 1 - c*gain407 n D c x

theorem linear407 (n : ℕ) (D c x a b : A) :
    adjust335 n D c x a b = unitStep407 n D c x * a + gain407 n D c x * b := by
  unfold adjust335 unitStep407 gain407
  ring

theorem slot407 (n : ℕ) (D c x a e z h : A) (r t : Aˣ) (s : A) :
    (r:A)*(↑t * adjust335 n D c x
      (normal381 r t (e*s)*z+normal381 r t a) h) =
      unitStep407 n D c x * (a+e*(s*z)) + (r:A)*↑t*gain407 n D c x*h := by
  have hh : (r:A)*↑t*(normal381 r t (e*s)*z+normal381 r t a) = a+e*(s*z) := by
    rw [mul_add,← mul_assoc _ (normal381 _ _ _),cancel381,cancel381]
    ring
  rw [← hh,linear407]
  ring

def rotated407 (e : Fin (N+1) → A) (J : Fin N → A) (j : Fin (N+1)) :=
  e j * Fin.cases (motive:=fun _ => A) 1 J j

def prefix407 (e : Fin (N+1) → A) (J : Fin N → A) (j : Fin (N+1)) :=
  prod333 (rotated407 e J) j * Fin.lastCases (motive:=fun _ => A) 1 J j

theorem resolve407 (e a y : Fin (N+1) → A) (J d : Fin N → A)
    (ht : y (Fin.last N) = a (Fin.last N))
    (hs : ∀ i : Fin N, y i.castSucc = J i * (a i.castSucc + e i.succ * y i.succ) + d i) :
    e 0*y 0 - (∑ j, prefix407 e J j * a j) =
      ∑ i : Fin N, prod333 (rotated407 e J) i.castSucc * d i := by
  let b := fun j : Fin (N+1) => Fin.lastCases (motive:=fun _ => A) 1 J j * a j
  have ht' : y (Fin.last N) = b (Fin.last N) := by simp [b,ht]
  have hs' (i : Fin N) :
      y i.castSucc = b i.castSucc + rotated407 e J i.succ * y i.succ + 1*d i := by
    rw [hs]
    simp only [b,rotated407,Fin.lastCases_castSucc,Fin.cases_succ]
    ring
  have he := telescope333 (rotated407 e J) b y 1 d ht' hs'
  have h₀ : rotated407 e J 0 = e 0 := by simp [rotated407]
  rw [h₀,one_mul] at he
  simpa only [b,prefix407,mul_assoc] using he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gain407
#print axioms Erdos366.Skeleton.Neutral.unitStep407
#print axioms Erdos366.Skeleton.Neutral.linear407
#print axioms Erdos366.Skeleton.Neutral.slot407
#print axioms Erdos366.Skeleton.Neutral.rotated407
#print axioms Erdos366.Skeleton.Neutral.prefix407
#print axioms Erdos366.Skeleton.Neutral.resolve407
