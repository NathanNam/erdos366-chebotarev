import SK1361End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 1350000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type) 
    (S c off : ℝ)

open Sensor Profile ProbeCalculus.Internal.Ctx


variable (α₁ β₁ : Ordinary1178 Q → ℝ) (Δ : ∀ u, Fin (A u).m → ℝ)
    (Γ : ProbeCalculus.Internal.Ctx M.series (fun j => whole1273 Q pp U (alphabet998 M P₀ j)))

theorem balance1362 (hc : ∀ u, c + ((A u).level : ℝ)*S ≤ a)
    (he : ∀ j, Γ.A j = env1274 Q pp U (alphabet998 M P₀ j)) (r₀ : ℝ) :
    let C := prices1253 P₀ M (given1256 Q) U (band1178 Q) (oldTop1256 Q) a (fun _ => off)
      α₁ β₁ (tilt1257 Q Δ) S (site1257 Q (a:=a) S c)
    let r := correction1361 (v:=v) (κ:=κ) Q U α₁ β₁ (tilt1257 Q Δ)
    let base := Asymptotic.mk M.U (fun j => subtraction1311 Q pp P₀ U S off M j.1)
    let B := ∑ i, charge1336 M S (Q.c i) P₀
    let D := sheets1254 pp M (shifts1256 A a S c)
    let W := cascades1257 Q pp M S c
    let X := ordinaryRequests1257 Q pp M S c Δ
    let y := fun j => (Prod.fst : whole1273 Q pp U (alphabet998 M P₀ j) → _)
    amount1247 Γ y W - amount1247 D (fun _ => id) (W ⊔ X) =
        (∑ i, C i) + Asymptotic.const M.U r₀ →
    (Γ.shift (fun _ => up c)).price + Γ.eval W y + B - base =
      (all1195 Q pp M S c Δ).cost -
      Asymptotic.const M.U (extra1195 pp S c + ∑ i, r i) + Asymptotic.const M.U r₀ := by
  intro C r base B D W X y h
  have hx : amount1247 D (fun _ => id) (W ⊔ X) = (all1195 Q pp M S c Δ).cost := by
    rw [sup_comm]
    exact pages1257 Q pp M S c Δ hc
  rw [hx,amount1247] at h
  rw [price_shift]
  simp only [he]
  have ht := subtract1361 Q pp P₀ M U S c off α₁ β₁ (tilt1257 Q Δ)
  dsimp only at ht
  change (∑ i, C i) + _ + B - base = - Asymptotic.const M.U (extra1195 pp S c + ∑ i, r i) at ht
  rw [add_right_comm Γ.price,sub_eq_iff_eq_add.mp h,sub_eq_add_neg _ (Asymptotic.const M.U _),← ht]
  abel


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.balance1362
