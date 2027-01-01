import CC77Selection
namespace Erdos366.RegisterGate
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
open Erdos366.MarkerGate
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
open Erdos366.ReplaceGate (Held)
open Erdos366.FreshGate (raw)
open Module
variable {F : Type} [Field F] [NumberField F] {D : ℕ} {S : Type} [Fintype S]

/-- Pull a list of original readings past an arbitrary observation map.
The same list can be tested on both sides of the shadow installation. -/
theorem reindex_price {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q : α → Type} (L : List (Request T P)) (f : ∀ i, Q i → P i)
    {V : α → Type} [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    (Γ : Ctx T V) (j : ∀ i, V i → Q i) :
    sequential (L.map (fun b => (⟨b.R, b.probe, fun i => b.port i ∘ f i⟩ : Request T Q))) Γ j =
      sequential L Γ (fun i => f i ∘ j i) := by
  induction L generalizing V with
  | nil => rfl
  | cons b L ih =>
    rw [List.map_cons,sequential,sequential]
    exact congrArg (_ + ·) (ih (Γ.att b.probe (fun i => b.port i ∘ f i ∘ j i))
      (fun i => j i ∘ Prod.fst))

theorem combine {α : Type} {u : Ultrafilter α}
    {a b c f g q h err : Asymptotic u}
    (charge : b - a - f = q) (nn : 0 ≤ q) (up : q ≤ h)
    (bound : 0 ≤ c - b - g ∧ c - b - g ≤ err) :
    0 ≤ c - a - f - g ∧ c - a - f - g ≤ h + err := by
  rw [show c - a - f - g = q + (c - b - g) by rw [← charge]; abel]
  exact ⟨add_nonneg nn bound.1,add_le_add up bound.2⟩

/-- One copy for a register, one output per nonnegative scale,
then every supported query. The total price is relative to the
incoming context and subtracts both sets of auxiliary seeds. -/
theorem common_output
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
        (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime])
        {P₀ : Z.ι → Type} [∀ i, Fintype (P₀ i)] [∀ i, Nonempty (P₀ i)]
        (Γ : Ctx Z.series P₀) (j : ∀ i, P₀ i → Code B) (R₀ R : List (Entry β E)),
        let c := fun i => 1/(2:ℝ)^f i
        let ε := Real.exp (-((Real.log G)^2))
        (letters Z.series tag (fun i => ↥(B i))).Ext Γ j →
        Loaded Z ι B tag c ε R₀ Γ j →
        ∃ (Q : Z.ι → Type) (_ : ∀ i, Fintype (Q i)) (_ : ∀ i, Nonempty (Q i))
          (Ξ : Ctx Z.series Q) (g : ∀ i, Q i → P₀ i),
          let link := fun i => j i ∘ g i
          let bill := sequential (requests Z ι B tag c ε R) Γ j
          let seed := deductions Z (batch G) tag c ε R
          let limit := Asymptotic.const Z.U (capacity (batch G) tag ε R)
          Γ.Ext Ξ g ∧ Loaded Z ι B tag c ε (R₀ ++ R) Ξ link ∧
          Ξ.price - Γ.price - seed = bill ∧ 0 ≤ bill ∧ bill ≤ limit ∧
          ∃ k : ∀ i, Copy (Ξ.A i) Y,
            Same path link Ξ k I (slack G) (cap t G) op r x t y ∧
            ∀ s : ℝ, 0 ≤ s →
            ∃ Δ : Ctx Z.series (fun i => (k i).V),
              let change := Δ.price - Γ.price - seed - Erdos366.BaseChange.seeds Z.series path (fun _ => s)
              Estimate path Ξ k x t y (fun _ => s) (cap t G) (slack G) link Δ ∧
              (0 ≤ change ∧ change ≤ limit + Erdos366.BaseChange.error Z.U
                (Fin (batch G) × Index E) t (fun _ => s) (cap t G) (slack G)) ∧
              (∀ l : List (Request Z.series (fun _ => Code B)),
                |sequential l Δ (fun i => link i ∘ (k i).run.back) - sequential l Ξ link| ≤
                  Erdos366.BaseChange.error Z.U (Fin (batch G) × Index E) t
                    (fun _ => s) (cap t G) (slack G)) ∧
              (∀ C : ℝ, Ready D (finrank ℚ E) G C → Within path Ξ k Δ (fun _ => s) t G C) ∧
              LiteralRates D (finrank ℚ E) G s path I op x t y Ξ link k Δ ∧
              ImageRates A D M I t y Ξ link k Δ s ∧ PlaceRates A D M I t y Ξ link k Δ s ∧
              let W := canonical Δ
              let a' := sample Δ (fun i => link i ∘ (k i).run.back)
              let z := sample Δ (fun i => basis ∘ y ∘ (k i).top)
              Through W I t (fun n i w => transformed A M B n (a' i w n)) z (s*marker G) ∧
              (0 < κ → ∀ (σ : E ≃ₐ[ℚ] E) (a b U : ℝ) (w : β → ℕ),
                0 < a → a ≤ b → 0 ≤ U → U ≤ s*marker G →
                Supports (R₀ ++ R) σ w a b U →
              ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : ℕ, max 1 (total w t) + n - 1 ≤ L →
                (∃ m : ℕ, L < m ∧ n ≤ v.resPrime.val^(m-L)) ∧
                ∀ m : ℕ, L < m → n ≤ v.resPrime.val^(m-L) → ∀ l,
                  W.Has (arithmetic Z (rootSector t) ι σ 0 (total w t) L m
                    (rise 0 (U/3^depth t) (Icc (a/κ) (b/κ))))
                    (fun i o => modO (v.resPrime.val^L) (coeff A.pos A.delta l (z i o)))) := by
  intro basis op x env
  obtain ⟨Y,fy,ny,V,path,y,r,_,layout,_,_,_,_,useTable,_⟩ := supply
  refine ⟨Y,fy,ny,V,path,y,r,layout,?_⟩
  intro K _ _ v κ Z ι P₀ _ _ Γ j R₀ R c ε ex old
  have hc : ∀ i, 0 < c i := by intro i; dsimp [c]; positivity
  obtain ⟨Q,fq,nq,Ξ,g,e,all,eq,nn,up⟩ :=
    make_register (Z := Z) (ι := ι) (A := B) (tag := tag) (c := c) (ε := ε) ex hc (Real.exp_pos _).le old R
  refine ⟨Q,fq,nq,Ξ,g,?_⟩
  intro link bill seed limit
  have joined := ex.trans e
  obtain ⟨k,same,go⟩ := useTable Z Ξ link (.inl joined)
  refine ⟨e,all,eq,nn,up,k,same,?_⟩
  intro s hs
  obtain ⟨Δ,estimate,budget,through,_,lit,img,pl⟩ := go s hs
  refine ⟨Δ,?_⟩
  intro change
  refine ⟨estimate,combine eq nn up estimate.2.2.2.2.1,?_,budget,lit,img,pl,?_⟩
  · intro l
    have rate := estimate.2.2.2.2.2.1
      (l.map (fun b => (⟨b.R,b.probe,fun i => b.port i ∘ link i⟩ : Request Z.series Q)))
    rw [reindex_price l link Δ (fun i => (k i).run.back),
      reindex_price l link Ξ (fun _ => id)] at rate
    exact rate
  intro W a' z
  refine ⟨through,?_⟩
  intro hk σ a b U w ha hab hu hU support
  obtain ⟨lo,hi,cover,marked⟩ :=
    select_markers (Z := Z) (A := B) (tag := tag) (c := c) joined hc tags all ha hab hu support Δ (fun i => (k i).run.back) estimate.2.1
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
end Erdos366.RegisterGate
