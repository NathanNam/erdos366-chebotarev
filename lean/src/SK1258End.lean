import SK1257End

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
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

variable (U : ∀ i, Win K (signal1256 Q i))
    (off α β : Ordinary1178 Q → ℝ) (δ : ∀ u, Fin (A u).m → ℝ)

theorem actual1258 (hv : v.resPrime ∈ P₀)
    (hc : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) =
      ((given1256 Q i).x z:K) / ((given1256 Q i).d:K))
    (ho : ∀ i, off i + 2*|(U i).slope v κ+tilt1257 Q δ i|/(band1178 Q i).lo ≤ a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ (M : ScaledModel v κ) (ι₀ : F →+* M.B) (c : ℝ),
    (∀ u, c + ((A u).level : ℝ)*S ≤ a) →
    ∀ {D : M.ι → Type} [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
      {Γ : ProbeCalculus.Internal.Ctx M.series D} (p : ∀ k, D k → sample1254 pp),
    (sheets1254 pp M (shifts1256 A a S c)).Ext Γ p →
    ∀ (W : Read M.series (fun _ => pageEnv1195 pp)) (f g e : Ordinary1178 Q → M.I → M.B),
    (∀ i, ∀ᶠ m in M.u, (M.lab m).av (f i m) =
      exp (-((S^2*(band1178 Q i).lo+α i) / M.b m))) →
    (∀ i, ∀ᶠ m in M.u, (M.lab m).av (g i m) =
      exp (-((S^2*(band1178 Q i).lo+α i+tilt1257 Q δ i) / M.b m))) →
    (∀ i, ∀ᶠ m in M.u, (M.lab m).av (e i m) =
      exp (-((S^2*(band1178 Q i).lo+α i+(S*(band1178 Q i).hi+β i)) / M.b m))) →
    (∀ i, tilt1257 Q δ i = 0 → ∀ᶠ m in M.u, g i m = f i m) →
    let R := ordinary1253 P₀ M ι₀ U (band1178 Q) (oldTop1256 Q) a off α β
      (tilt1257 Q δ) (readOff1256 Q pp M) S (site1257 Q (a:=a) S c) f g e
    let C := prices1253 P₀ M (given1256 Q) U (band1178 Q) (oldTop1256 Q) a off α β
      (tilt1257 Q δ) S (site1257 Q (a:=a) S c)
    ∃ r : ℝ, |r| ≤ ε ∧
      amount1247 (attach1247 (joined1248 R) Γ p) (fun k y => p k y.1) W -
      amount1247 Γ p (W ⊔ ordinaryRequests1257 Q pp M S c δ) =
        (∑ i, C i) + Asymptotic.const M.U r := by
  have ht := family1253 (A:=F) (v:=v) (κ:=κ) P₀ (given1256 Q) U (band1178 Q)
    (oldTop1256 Q) a off α β (tilt1257 Q δ) hv hc hx ho ε hε
  filter_upwards [ht] with S hS M ι₀ c hfloor D _ _ Γ p hp W f g e hf hg he htie
  obtain ⟨ha,hl,htap⟩ := locations1256 Q pp M S c hp hfloor
  exact hS M ι₀ p (readOff1256 Q pp M) W ha hl (site1257 Q (a:=a) S c)
    (fun i => sub_nonneg.mpr (hfloor i.1.1)) htap f g e hf hg he htie

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actual1258
