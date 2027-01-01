import SK659End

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
variable {F : Type} [Field F] {K X J D : Type} [Field K] {A : Env X} {N M : ℕ}
    (P : WindowPrice.Mux K A J D M) (b : ℝ)
    (w η : F) (p : Fin M → Fin N) (c : D → Fin (M+1) → Fin 4)
local notation "ν₀" => Var (P.Assign b) P.Term
set_option maxHeartbeats 5100000
set_option maxRecDepth 17000

variable (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
local notation "Z₀" => shell659 P b w η p c τ z
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀

variable [CharZero F] [IsAlgClosed F]

def unit660 (x : P.Assign b) (s : D) (j : Fin (M+1)) : ℂ :=
  z (some (.inl ⟨s,j,some (P.core s)⟩)) * τ (Seed.value F (x.2 ⟨s,j,P.core s⟩))

theorem modulus660 {a m : ℝ} {C : D → ℝ} {R : D → Fin (M+1) → ℝ} {T : Fin M → ℝ}
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-m) (fun l => shift384 P b C R T l -
      b*sensorF210 P b a l))) (x : P.Assign b) (s : D) (j : Fin (M+1)) :
    ‖unit660 P b τ z x s j‖ = 1 := by
  rw [unit660,norm_mul,Seed.norm_embedding_value,mul_one,hz]
  change Real.exp (0-b*0) = 1
  rw [mul_zero,sub_zero,Real.exp_zero]

variable [Fintype D] [Fintype J] (ι : K →+* F)

theorem local660 (H : ℝ) (s : D) (j : Fin M) (x : P.Assign b)
    (hs : ∀ l : P.Piece s, l = P.core s) (hd : (P.win s).d = 1) :
    ev331 U₀ τ Z₀ (local333 P b (P.rig ι 1 H true b) f₀ x s j.castSucc) =
      τ (ι ((P.win s).x (x.1 (P.page s j)) : K)) +
      unit660 P b τ z x s j.castSucc * τ (η^(c s j.castSucc).val) := by
  rw [local333, Finset.sum_eq_single (P.core s) (fun l _ hl => (hl (hs l)).elim) (by simp)]
  rw [map_add,map_mul,insert331,insert331,insert331,MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X',Function.comp_apply,MvPolynomial.eval₂Hom_C]
  simp [WindowPrice.Mux.rig,WindowPrice.Mux.coefficient,WindowPrice.Mux.carrier,
    hd,noise659,unit660]
  ring

theorem tail660 (H : ℝ) (s : D) (x : P.Assign b)
    (hs : ∀ l : P.Piece s, l = P.core s) (hd : (P.win s).d = 1) :
    ev331 U₀ τ Z₀ (local333 P b (P.rig ι 1 H true b) f₀ x s (Fin.last M)) =
      unit660 P b τ z x s (Fin.last M) * τ (η^(c s (Fin.last M)).val) := by
  rw [local333, Finset.sum_eq_single (P.core s) (fun l _ hl => (hl (hs l)).elim) (by simp)]
  rw [map_add,map_mul,insert331,insert331,insert331,MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X',Function.comp_apply,MvPolynomial.eval₂Hom_C]
  simp [WindowPrice.Mux.rig,WindowPrice.Mux.coefficient,WindowPrice.Mux.carrier,
    hd,noise659,unit660]
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unit660
#print axioms Erdos366.Skeleton.Neutral.modulus660
#print axioms Erdos366.Skeleton.Neutral.local660
#print axioms Erdos366.Skeleton.Neutral.tail660
