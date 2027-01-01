import CC77List
namespace Erdos366.RegisterGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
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

omit [NumberField E] [IsGalois ℚ E] in
theorem letter_floor (ex : (letters Z.series tag (fun i => ↥(A i))).Ext Γ j) (l : β) :
    Γ.Typed (tag l) (X := fun _ => ↥(A l)) (fun i w => j i w l) ∧
    Γ.At (X := fun _ => ↥(A l)) 0 (fun i w => j i w l) := by
  have h := Ctx.assigns_base Z.series (X := fun _ => ∀ l, ↥(A l))
    (fun _ => background (fun i => ↥(A i)) tag)
  exact (Erdos366.RawLetters.letters_iff (Γ := Γ) (A := fun i => ↥(A i))
    (tag := tag) (f := j)).mp ⟨h.1.ext ex,h.2.ext ex⟩ l

omit [IsGalois ℚ E] in
theorem observed_floor (ex : (letters Z.series tag (fun i => ↥(A i))).Ext Γ j)
    (ι : E →+* ℂ_[v.resPrime]) (z : Entry β E × Fin d) :
    Held (X := Z.R) Γ (tag z.1.leaf) 0 (fun i w => readRaw Z ι A z i (j i w)) := by
  obtain ⟨ht,hz⟩ := letter_floor (Z := Z) (A := A) (tag := tag) ex z.1.leaf
  let f := fun i (b : ↥(A z.1.leaf)) => Z.sec (branchOf (v := v) ι z.1.aut (b.val z.2)) i
  refine ⟨?_,hz.map f⟩
  filter_upwards [ht] with i h
  exact fun _ _ e => congrArg (f i) (h e)

omit [IsGalois ℚ E] in
/-- Extend any prior letter context. Old markers persist and the newly
requested list has its own exact seed accounting and a capacity ceiling. -/
theorem make_register (ex : (letters Z.series tag (fun i => ↥(A i))).Ext Γ j)
    (hc : ∀ i, 0 < c i) (he : 0 ≤ ε)
    (old : Loaded Z ι A tag c ε R₀ Γ j) (R : List (Entry β E)) :
    ∃ (Q : Z.ι → Type) (_ : ∀ i, Fintype (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Ξ : Ctx Z.series Q) (g : ∀ i, Q i → P i),
      Γ.Ext Ξ g ∧ Loaded Z ι A tag c ε (R₀ ++ R) Ξ (fun i => j i ∘ g i) ∧
      Ξ.price - Γ.price - deductions Z d tag c ε R = sequential (requests Z ι A tag c ε R) Γ j ∧
      0 ≤ sequential (requests Z ι A tag c ε R) Γ j ∧
      sequential (requests Z ι A tag c ε R) Γ j ≤ Asymptotic.const Z.U (capacity d tag ε R) := by
  let q := fun z : Entry β E × Fin d => scalarCost tag ε z.1
  have fee : ∀ z : Entry β E × Fin d, (windowAt Z tag c ε z).defect (Probe.tap 0) =
      Asymptotic.const Z.U (q z) := fun z =>
    window_price Z (tag z.1.leaf) (hc z.1.leaf) z.1.pos z.1.order he z.1.floor
  obtain ⟨Q,fq,nq,Ξ,g,e,h,eq,nn,up⟩ :=
    attach_priced (u := Z.U) (T := Z.series) (X := Z.R) (Q := P) (ι := Entry β E × Fin d)
      (P := fun _ => ∀ l, ↥(A l)) (I := fun z : Entry β E × Fin d => tag z.1.leaf) (windowAt Z tag c ε) (readRaw Z ι A) q
      fee (expand d R) Γ j (observed_floor (Z := Z) (A := A) (tag := tag) ex ι)
  have eq' : ((expand d R).map q).sum = capacity d tag ε R := sum_expand d tag ε R
  rw [eq'] at up
  refine ⟨Q,fq,nq,Ξ,g,e,?_,eq,nn,up⟩
  intro r hr k
  rcases List.mem_append.mp hr with h₀|h₁
  · exact (old r h₀ k).ext e
  · exact h (r,k) (List.mem_flatMap.mpr ⟨r,h₁,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩)

end
end Erdos366.RegisterGate
