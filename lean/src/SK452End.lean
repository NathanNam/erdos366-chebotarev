import SK445End
import SK296End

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


open Gauss PowerPrice Finset WindowPrice
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N m : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (w : F) (i k : Fin 2) (p : Fin N → Fin (2*(m+1)))
local notation "ν₀" => Var (P.Assign b) P.Term
set_option maxHeartbeats 8900000

def sign452 (F : Type) [Field F] (i : Fin 2) : F := ![1,-1] i

def phase452 : ν₀ → F
  | .inl ⟨_,j,none⟩ => Fin.cases 1 (fun l => w^(p l).val) j
  | .inl ⟨s,j,some _⟩ => Fin.lastCases 1 (fun _ => sign452 F (![i,k] s)) j
  | .inr _ => 1

theorem torsion452 (hw : w^(2*(m+1)) = 1) :
    phases209 (phase452 P b w i k p) := by
  rintro (⟨s,j,_|c⟩|y)
  · refine ⟨2*(m+1),by omega,?_⟩
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [phase452]
    · simp only [phase452,Fin.cases_succ]
      rw [← pow_mul,mul_comm (p l).val,pow_mul w (2*(m+1)),hw,one_pow]
  · refine ⟨2,by decide,?_⟩
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [phase452]
    · simp only [phase452,Fin.lastCases_castSucc]
      generalize ![i,k] s = a
      fin_cases a <;> simp [sign452]
  · exact ⟨1, by decide, one_pow 1⟩

theorem pulse452 (s : Fin 2) (j : Fin N) :
    phase452 P b w i k p (pulse290 P b s j.succ) = w^(p j).val := by
  change phase452 P b w i k p (.inl ⟨s,j.succ,none⟩) = _
  simp only [phase452,Fin.cases_succ]

theorem live452 (s : Fin 2) (j : Fin N) (c : P.Piece s) :
    phase452 P b w i k p (.inl ⟨s,j.castSucc,some c⟩) = sign452 F (![i,k] s) := by
  simp [phase452]

theorem tail452 (s : Fin 2) (c : P.Piece s) :
    phase452 P b w i k p (.inl ⟨s,Fin.last N,some c⟩) = 1 := by
  simp [phase452]

theorem perturb452 (τ : F →+* ℂ) (a x z : ℂ) :
    a * (x + τ (sign452 F i)*z) = perturb296 (a*x) (a*z) i := by
  fin_cases i <;> simp [sign452, perturb296] <;> ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sign452
#print axioms Erdos366.Skeleton.Neutral.phase452
#print axioms Erdos366.Skeleton.Neutral.torsion452
#print axioms Erdos366.Skeleton.Neutral.pulse452
#print axioms Erdos366.Skeleton.Neutral.live452
#print axioms Erdos366.Skeleton.Neutral.tail452
#print axioms Erdos366.Skeleton.Neutral.perturb452
