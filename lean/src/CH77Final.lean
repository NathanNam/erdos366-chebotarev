import CH77Base
namespace Erdos366.LoadGate
open Erdos366.PortGate
open Erdos366.OmitGate
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000
open Erdos366.ImageGate
open OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation (Chart)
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
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J : ℕ}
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
variable {β : Type} [Fintype β] {G : ℕ}
open Erdos366.ReplaceGate (Held)
open Erdos366.FreshGate (raw)
open Module
set_option maxHeartbeats 5200000
variable {μ : Type} [Fintype μ]
    {B : μ → β → Set (Fin (batch G) → 𝓞 E)}
    [∀ a i, Fintype ↥(B a i)] [∀ a i, Nonempty ↥(B a i)]
    {M : μ → β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)} {δ : μ → 𝓞 E}
    {tag : β → Sector} {I : Sector} {t : Tree β Unit}
    {f : β → ℕ} {D : ℕ}

/-- Fresh input contexts, two rounds of loading and a test of any
selection. Neither a common base nor a loaded list is assumed. The
input choices precede s, but the installed shadows may depend on s. -/
theorem loaded_jets [Nonempty μ] (Z : ScaledModel v κ)
    (e : μ → E →+* ℂ_[v.resPrime]) (R₀ R : μ → List (Entry β E))
    (ord : Ordered I t) (tags : labels tag t) (down : Downward G t f)
    (lg : 4 ≤ Real.log G) (hb : 0 < batch G) (dep : depth t ≤ D)
    (center : Centered (radius G) (rootSector t))
    {Y : μ → Type} [∀ a, Fintype (Y a)] [∀ a, Nonempty (Y a)]
    {V : ∀ a, Env (Y a)} {p : ∀ a, Path (background (fun i => ↥(B a i)) tag) (V a)}
    {r : μ → Design} {o : ∀ a, Y a → Vec (Fin (batch G) × Index E)}
    (la : ∀ a, Layout I (slack G) (cap t G)
      (fun _ => Erdos366.QuotientTerm.coordinates (table hb (δ a) (frame E)))
      (r a) (Erdos366.ImageGate.inputs (M a) (B a)) t (p a) (o a)) :
    let d := batch G
    let c := fun i => 1/(2:ℝ)^f i
    let ε := Real.exp (-((Real.log G)^2))
    let A := (Finset.univ : Finset μ).toList
    let bills := fun a => alone Z (e a) (B a) tag c ε (R₀ a)
    let base := ∑ a, (letters Z.series tag (fun i => ↥(B a i))).price
    let seed₀ := ∑ a, deductions Z d tag c ε (R₀ a)
    let seed := (A.map fun a => deductions Z d tag c ε (R a)).sum
    let cost₀ := ∑ a, Asymptotic.const Z.U (capacity d tag ε (R₀ a))
    let cost := Asymptotic.const Z.U (A.map fun a => capacity d tag ε (R a)).sum
    ∃ (P : Z.ι → Type) (_ : ∀ i, Fintype (P i)) (_ : ∀ i, Nonempty (P i))
      (Γ : Ctx Z.series P) (j : ∀ a i, P i → Erdos366.ImageGate.Code (B a)),
      let L := (positions d A R).map (requestAt Z e B tag c ε j)
      let paid := sequential L Γ (fun _ => id)
      (∀ a, (letters Z.series tag (fun i => ↥(B a i))).Ext Γ (j a)) ∧
      (∀ a, Loaded Z (e a) (B a) tag c ε (R₀ a) Γ (j a)) ∧
      Γ.price - base - seed₀ = ∑ a, bills a ∧
      (∀ a, 0 ≤ bills a ∧ bills a ≤ Asymptotic.const Z.U (capacity d tag ε (R₀ a))) ∧
      ∃ (V : Z.ι → Type) (_ : ∀ i, Fintype (V i)) (_ : ∀ i, Nonempty (V i))
        (Ω : Ctx Z.series V) (g : ∀ i, V i → P i),
        let link := fun a i => j a i ∘ g i
        Γ.Ext Ω g ∧ (∀ a, Loaded Z (e a) (B a) tag c ε (R₀ a ++ R a) Ω (link a)) ∧
        Ω.price - Γ.price - seed = paid ∧ 0 ≤ paid ∧ paid ≤ cost ∧
        Ω.price - base - seed₀ - seed = (∑ a, bills a) + paid ∧
        (0 ≤ Ω.price - base - seed₀ - seed ∧ Ω.price - base - seed₀ - seed ≤ cost₀ + cost) ∧
        Follow Γ (fun _ => id) L Ω g ∧
        ∀ s : ℝ, 0 ≤ s →
        let u := fun a => Set.range (table hb (δ a) (frame E) ∘ o a)
        let z := based hb δ M B link
        let S := s * (batch G : ℝ) * (rootSector t).mass
        (0 ≤ S ∧ (0 < s → 0 < S)) ∧
        ∃ (Q : Z.ι → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
          (Δ : Ctx Z.series Q) (k : ∀ i, Q i → V i) (y : ∀ a i, Q i → Extension (batch G) (δ a)),
          Erdos366.OmitGate.Installed Ω I z t D (finrank ℚ E) G s u Δ k y ∧
          MarkedFamily Z B M tag f I t s hb Ω link Δ k y ∧
          ∀ {ρ : Type} [Fintype ρ] [Nonempty ρ] (σ : ρ → μ),
            ∃ (W : Z.ι → Type) (_ : ∀ i, Finite (W i)) (_ : ∀ i, Nonempty (W i))
              (Ξ : Ctx Z.series W) (l : ∀ i, W i → V i)
              (w : ∀ b i, W i → Extension (batch G) (δ (σ b))),
              Erdos366.OmitGate.Installed (R := fun b => Extension (batch G) (δ (σ b)))
                Ω I (fun b => z (σ b)) t D (finrank ℚ E) G s (fun b => u (σ b)) Ξ l w ∧
              MarkedFamily Z (fun b => B (σ b)) (fun b => M (σ b)) tag f I t s hb
                Ω (fun b => link (σ b)) Ξ l w ∧
              Comparisons Ω I z t D (finrank ℚ E) G s Δ k y σ Ξ l w ∧
              Erdos366.DualGate.Direct t D (finrank ℚ E) G s Δ k y σ Ξ l w := by
  intro d c ε A bills base seed₀ seed cost₀ cost
  have hc : ∀ l, 0 < c l := fun l => by unfold c; positivity
  have he : 0 ≤ ε := (Real.exp_pos _).le
  obtain ⟨P,fp,np,Γ,j,ex,old,prev,charge⟩ := independent_base Z e B tag hc he R₀
  refine ⟨P,fp,np,Γ,j,?_⟩
  intro L paid
  refine ⟨ex,old,prev,charge,?_⟩
  obtain ⟨V,fv,nv,Ω,g,ext,obs,net,nn,up,post⟩ :=
    load_all (j := j) ex hc he old R A (by intro a; simp [A])
  refine ⟨V,fv,nv,Ω,g,?_⟩
  intro link
  have total : Ω.price - base - seed₀ - seed = (∑ a, bills a) + paid := by
    have v₀ : Γ.price - base - seed₀ = ∑ a, bills a := prev
    have v₁ : Ω.price - Γ.price - seed = paid := net
    rw [← v₀,← v₁]
    abel
  refine ⟨ext,obs,net,nn,up,total,?_,post,?_⟩
  · rw [total]
    exact ⟨add_nonneg (Finset.sum_nonneg (fun a _ => (charge a).1)) nn,
      add_le_add (Finset.sum_le_sum (fun a _ => (charge a).2)) up⟩
  intro s hs
  exact installed_jets (Z := Z) (Γ := Ω) (j := link) (B := B) (M := M) (δ := δ)
    ord tags down hs lg hb dep center (fun a => (ex a).trans ext) la

end
end Erdos366.LoadGate
