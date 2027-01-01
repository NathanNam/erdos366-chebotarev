import CC77Context
namespace Erdos366.RegisterGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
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
variable {A : β → Set (Fin d → 𝓞 E)} [∀ i, Fintype ↥(A i)] [∀ i, Nonempty ↥(A i)]
    {tag : β → Sector} {c : β → ℝ} {ε : ℝ} {R₀ R : List (Entry β E)}
    {P : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx Z.series P} {j : ∀ i, P i → ∀ l, ↥(A l)}


variable {Q : Z.ι → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx Z.series Q} {g : ∀ i, Q i → P i} {a b U : ℝ}

omit [IsGalois ℚ E] in
theorem entry_read (ex : (letters Z.series tag (fun i => ↥(A i))).Ext Γ j)
    (hc : ∀ i, 0 < c i) (loaded : Loaded Z ι A tag c ε R Γ j) (ext : Γ.Ext Δ g)
    (r : Entry β E) (mem : r ∈ R) (up : U ≤ r.height) (k : Fin d) :
    (canonical Δ).Has
      (Z.win (tag r.leaf) .id 0 (rise 0 U (physical (c r.leaf) r.lo r.hi ε)))
      (observed Z ι r.aut (canonical Δ) (A := A r.leaf)
        (fun i u => sample Δ (fun i => j i ∘ g i) i u r.leaf) k) := by
  have supplied := (loaded r mem k).ext ext
  have ht := (observed_floor (Z := Z) (A := A) (tag := tag) (ex.trans ext) ι (r,k)).1
  have h := (Erdos366.FreshGate.realize (p := windowAt Z tag c ε (r,k)) ht).mpr supplied
  exact h.mono (lower_window Z (tag r.leaf) (hc r.leaf) r.pos up)

omit [IsGalois ℚ E] in
/-- Select after extension. The branch, the bands and the mask do
not enter into the choice of context or of its letter map. -/
theorem select_markers {t : Tree β Unit} {w : β → ℕ}
    (ex : (letters Z.series tag (fun i => ↥(A i))).Ext Γ j)
    (hc : ∀ i, 0 < c i) (tags : labels tag t)
    (loaded : Loaded Z ι A tag c ε R Γ j)
    (ha : 0 < a) (hab : a ≤ b) (hu : 0 ≤ U) (support : Supports R σ w a b U)
    (Δ : Ctx Z.series Q) (g : ∀ i, Q i → P i) (ext : Γ.Ext Δ g) :
    let a₀ := sample Δ (fun i => j i ∘ g i)
    ∃ lo hi : β → ℝ, (∀ i, 0 < w i → 0 < lo i ∧ Icc a b ⊆ Icc (lo i) (hi i)) ∧
      Leaves (fun B l => Marked Z ι σ (canonical Δ) B (w l) (c l)
        (lo l) (hi l) ε U (fun i r => a₀ i r l)) t := by
  intro a₀
  have chooseR : ∀ l, ∃ r : Entry β E, 0 < w l → r ∈ R ∧ r.leaf = l ∧ r.aut = σ ∧
      Icc a b ⊆ Icc r.lo r.hi ∧ U ≤ r.height := by
    intro l
    by_cases h : 0 < w l
    · obtain ⟨r,h'⟩ := support.2 l h
      exact ⟨r,fun _ => h'⟩
    · exact ⟨⟨l,σ,a,b,U,ha,hab,hu⟩,fun p => (h p).elim⟩
  choose r hr using chooseR
  refine ⟨fun l => (r l).lo,fun l => (r l).hi,
    fun l h => ⟨(r l).pos,(hr l h).2.2.2.1⟩,?_⟩
  refine pass_leaves (P := fun B l => B = tag l) ?_ tags
  intro B l eq
  subst B
  obtain ⟨ht,hz⟩ := letter_floor (Z := Z) (A := A) (tag := tag) (ex.trans ext) l
  constructor
  · have ty : (canonical Δ).Typed (tag l) (X := fun _ => ↥(A l)) (fun i r => a₀ i r l) :=
      Internal.World.generic_typed (Γ := Δ) (X := fun _ => ↥(A l))
        (x := fun i r => j i (g i r) l) ht
    have atz : (canonical Δ).At (X := fun _ => ↥(A l)) 0 (fun i r => a₀ i r l) :=
      Internal.World.generic_at (Γ := Δ) (X := fun _ => ↥(A l))
        (x := fun i r => j i (g i r) l) hz
    exact fun k => ⟨ty.map (fun _ b => b.val k),atz.map (fun _ b => b.val k)⟩
  intro pos
  refine ⟨le_antisymm (support.1 l) pos,fun k => ?_⟩
  obtain ⟨mem,hl,hs,_,up⟩ := hr l pos
  have hw := entry_read (Z := Z) (A := A) (tag := tag) ex hc loaded ext (r l) mem up k
  let value : β → (E ≃ₐ[ℚ] E) → Prop := fun b τ =>
    (canonical Δ).Has (Z.win (tag b) .id 0 (rise 0 U (physical (c b) (r l).lo (r l).hi ε)))
      (observed Z ι τ (canonical Δ) (A := A b) (fun i u => a₀ i u b) k)
  exact (congrArg₂ value hl hs).mp hw

end
end Erdos366.RegisterGate
