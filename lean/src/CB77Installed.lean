import CB77Context
import CB77Finish
namespace Erdos366.MarkerGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}
open Erdos366.CoordinateGate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.BaseChange Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof Erdos366.ShadowHeight
open Erdos366.TapPrice Erdos366.Projection Erdos366.ImageGate Erdos366.SameGate
open Erdos366.DigitMotion (letters)
open Erdos366.BillGate Erdos366.UnderMarkers
open scoped Classical
set_option maxRecDepth 7500
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {β : Type} [Fintype β] {G : ℕ}

open Module
variable {F : Type} [Field F] [NumberField F] {D : ℕ} {S : Type} [Fintype S]

/-- Use one persistent table for every request. The added context
supplies the windows before the copy is chosen. The comparison rates
and all orders on the literal output hold in the same installation.
No cost assertion is made for creating the window context. -/
theorem installed_coordinates
    {P : WindowPrice.System F} {a₀ size width : ℝ} {A : Sites (𝓞 E) S (batch G)}
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)}
    {B : β → Set (Fin (batch G) → 𝓞 E)} [∀ i, Fintype ↥(B i)] [∀ i, Nonempty ↥(B i)]
    {I : Sector} {t : Tree β Unit} {tag : β → Sector} {lengths : S → ℕ} {f : β → ℕ}
    (ord : Ordered I t) (tags : labels tag t) (down : Downward G t f)
    (supply : Persistent P a₀ A D M B I t tag size lengths width) :
    let basis := table A.pos A.delta (frame E)
    let op : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates basis
    let x := Erdos366.ImageGate.inputs M B
    let env := background (fun i => ↥(B i)) tag
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (path : Path env V)
      (y : Y → Vec (Fin (batch G) × Index E)) (r : Design),
      Layout I (slack G) (cap t G) op r x t path y ∧
      ∀ {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
        (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
        (a b U : ℝ) (w : β → ℕ) (lo hi : β → ℝ),
        0 < κ → 0 < a → a ≤ b → 0 ≤ U → (∀ l, w l ≤ 1) →
        (∀ i, 0 < w i → 0 < lo i ∧ Icc a b ⊆ Icc (lo i) (hi i)) →
        ∃ (Q : Z.ι → Type) (_ : ∀ i, Fintype (Q i)) (_ : ∀ i, Nonempty (Q i))
          (Ξ : Ctx Z.series Q) (j : ∀ i, Q i → Code B),
          (letters Z.series tag (fun i => ↥(B i))).Ext Ξ j ∧
          ∃ k : ∀ i, Copy (Ξ.A i) Y,
            Same path j Ξ k I (slack G) (cap t G) op r x t y ∧
            ∀ s : ℝ, 0 ≤ s → U ≤ s*marker G →
            ∃ Δ : Ctx Z.series (fun i => (k i).V),
              Estimate path Ξ k x t y (fun _ => s) (cap t G) (slack G) j Δ ∧
              LiteralRates D (finrank ℚ E) G s path I op x t y Ξ j k Δ ∧
              ImageRates A D M I t y Ξ j k Δ s ∧ PlaceRates A D M I t y Ξ j k Δ s ∧
              let W := canonical Δ
              let z := sample Δ (fun i => basis ∘ y ∘ (k i).top)
              ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : ℕ, max 1 (total w t) + n - 1 ≤ L →
                (∃ m : ℕ, L < m ∧ n ≤ v.resPrime.val^(m-L)) ∧
                ∀ m : ℕ, L < m → n ≤ v.resPrime.val^(m-L) → ∀ l,
                  W.Has (arithmetic Z (rootSector t) ι σ 0 (total w t) L m
                    (rise 0 (U/3^depth t) (Icc (a/κ) (b/κ))))
                    (fun i o => modO (v.resPrime.val^L) (coeff A.pos A.delta l (z i o))) := by
  intro basis op x env
  obtain ⟨Y,fy,ny,V,path,y,r,_,layout,_,_,_,_,useTable,_⟩ := supply
  refine ⟨Y,fy,ny,V,path,y,r,layout,?_⟩
  intro K _ _ v κ Z ι σ a b U w lo hi hk ha hab hu one cover
  obtain ⟨Q,fq,nq,Ξ,j,e,ready⟩ := prepare Z ι σ B tags one (fun i => 1/(2:ℝ)^f i)
    lo hi (Real.exp (-((Real.log G)^2))) U
  obtain ⟨k,same,go⟩ := useTable Z Ξ j (.inl e)
  refine ⟨Q,fq,nq,Ξ,j,e,k,same,?_⟩
  intro s hs hU
  obtain ⟨Δ,estimate,_,through,_,lit,img,pl⟩ := go s hs
  refine ⟨Δ,estimate,lit,img,pl,?_⟩
  intro W z
  have marked := ready Δ (fun i => (k i).run.back) estimate.2.1
  have typed : W.Typed (rootSector t) (X := fun _ => Vec (Fin (batch G) × Index E))
      (sample Δ (fun i => y ∘ (k i).top)) :=
    Internal.World.generic_typed (Γ := Δ) (X := fun _ => Vec (Fin (batch G) × Index E))
      (x := fun i => y ∘ (k i).top) estimate.2.2.1
  have hz : W.Typed (rootSector t) z := typed.map (fun _ => basis)
  have height : U/3^depth t ≤ s*marker G :=
    (div_le_self hu (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hU
  exact marked_coordinates (M := M) (hd := A.pos) (z := z) hk ha hab hu height
    ord down cover marked hz through

end
end Erdos366.MarkerGate
