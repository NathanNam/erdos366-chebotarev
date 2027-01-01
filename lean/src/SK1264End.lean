import SK1263End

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

open Gauss PowerPrice
variable (U : ∀ i, Win K (signal1256 Q i))
    {X : Type} [Fintype X] (x : Ordinary1178 Q → X → K)

theorem states1264 (V : Finset (FinPlace K))
    (hc : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1)
    (κ₀ C₀ : ℝ) :
    ∀ᶠ off : ℝ in atBot, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ (o : Option (K →+* ℂ)) (v : FinPlace K), v.resPrime ∈ P₀ →
    ∀ k : ℝ, k = 0 ∨ k = κ₀ →
    ∀ ε : ℝ, 0 < ε →
    let α := base1263 Q U x κ₀ C₀ o
    let β := tail1263 Q U κ₀ o
    let Δ := tilt1263 Q κ₀ δ o
    ∀ᶠ S : ℝ in atTop, ∀ (M : ScaledModel v k) (ι₀ : F →+* M.B) (c : ℝ),
    (∀ u, c + ((A u).level : ℝ)*S ≤ a) →
    ∀ {D : M.ι → Type} [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
      {Γ : ProbeCalculus.Internal.Ctx M.series D} (p : ∀ k, D k → sample1254 pp),
    (sheets1254 pp M (shifts1256 A a S c)).Ext Γ p →
    ∀ (W : Read M.series (fun _ => pageEnv1195 pp))
      {ν : M.I → Type} [∀ k, Finite (ν k)] (G : M.I → Arena F M.B)
      (w : ∀ k, ν k → ℝ) (j : ∀ k, labels1262 Q → ν k),
    (∀ᶠ k in M.u, (G k).Generic (M.lab k).toPriceAt) →
    (∀ᶠ k in M.u, ∀ i z, w k (j k ⟨i,z⟩) = scores1263 Q U x κ₀ C₀ δ S o i z / M.b k) →
    let f := coeff1262 Q M G w j 0
    let g := coeff1262 Q M G w j 1
    let e := coeff1262 Q M G w j 2
    let R := ordinary1253 P₀ M ι₀ U (band1178 Q) (oldTop1256 Q) a (fun _ => off) α β
      (tilt1257 Q Δ) (readOff1256 Q pp M) S (site1257 Q (a:=a) S c) f g e
    let C := prices1253 P₀ M (given1256 Q) U (band1178 Q) (oldTop1256 Q) a (fun _ => off) α β
      (tilt1257 Q Δ) S (site1257 Q (a:=a) S c)
    ∃ r : ℝ, |r| ≤ ε ∧
      amount1247 (attach1247 (joined1248 R) Γ p) (fun k y => p k y.1) W -
      amount1247 Γ p (W ⊔ ordinaryRequests1257 Q pp M S c Δ) =
        (∑ i, C i) + Asymptotic.const M.U r := by
  filter_upwards [exterior1260 Q U V hs a κ₀] with off ho
  filter_upwards [avoid1259 Q κ₀] with δ hd o v hv k hk ε hε α β Δ
  have hh : ∀ i, tilt1257 Q Δ i = 0 → mode1178 Q i = true :=
    fun i => (hd.2 (o.map InfinitePlace.mk) i).mp
  have h := sampled1262 (F:=F) (v:=v) (κ:=k) Q pp P₀ U (fun _ => off) α β Δ hv hc hx
    (ho δ hd.1 (o.map InfinitePlace.mk) v k hk) hh ε hε
  filter_upwards [h] with S hS M ι₀ c hfloor D _ _ Γ p hp W ν _ G w j hg hw
  exact hS M ι₀ c hfloor p hp W G w j (scores1263 Q U x κ₀ C₀ δ S o) hg hw
    (matches1263 Q U x κ₀ C₀ δ S o)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.states1264
