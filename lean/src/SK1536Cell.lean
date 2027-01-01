import SK1536Replay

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


open Erdos366.MixedGate Erdos366.Projection Erdos366.RegisterGate Erdos366.TapPrice
open Erdos366.RemovalGate Erdos366.DigitMotion
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.RingGate Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.PacketFamily Erdos366.SourceCost Erdos366.RawPacket Erdos366.ShadowGate
open Erdos366.ImageGate Erdos366.AgreeGate
open Module
open scoped NumberField
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxRecDepth 16000
set_option maxHeartbeats 7200000

variable {δ : 𝓞 E} {tag : L → Sector} {t : Tree L Unit}
  (b : Cell1504 G δ tag Erdos366.ShadowAngles.ambient t)
  {v : FinPlace E} (T : ScaledModel v 0)

omit [IsGalois ℚ E] in
theorem lettersIso1536 :
    letI : ∀ l, Fintype ↥(b.leaf.L l) := b.leaf.fin
    letI : ∀ l, Nonempty ↥(b.leaf.L l) := b.leaf.ne
    ∃ e : b.X ≃ Erdos366.ImageGate.Code b.leaf.L, ⇑e = b.leaf.f ∧
      (letters T.series tag (fun l => ↥(b.leaf.L l))).Iso
        (Ctx.base T.series (fun _ => b.A)) (fun _ => e) := by
  let : ∀ l, Fintype ↥(b.leaf.L l) := b.leaf.fin
  let : ∀ l, Nonempty ↥(b.leaf.L l) := b.leaf.ne
  have bij : Function.Bijective b.leaf.f := by
    constructor
    · intro x y eq
      apply b.free.1.1
      funext a
      exact eq
    · intro x
      obtain ⟨w,hw⟩ := b.free.1.2 (fun _ => x)
      exact ⟨w,congrFun hw ()⟩
  let e := Equiv.ofBijective b.leaf.f bij
  refine ⟨e,rfl,.of_forall fun _ J x y => ?_,.of_forall fun i => ?_⟩
  · exact ⟨fun h => b.leaf.loc h,fun h => b.free.2 J x y (fun _ => h)⟩
  · simp only [letters,Ctx.base_b,Body.comap_tap]
    exact le_antisymm (Body.tap_mono _ _ fun _ _ f => e.injective f)
      (Body.tap_mono _ _ fun _ _ f => congrArg e f)

omit [IsGalois ℚ E] in
theorem cellPrice1536 (s : Finset (FinPlace E)) (hb : 0 < batch G)
    (hδ : ∀ w ∈ s, OneStep w δ) (m : ↥s → ℕ) (dep : 0 < depth t)
    (h : ℝ) (hh : 0 ≤ h) (top : h ≤ marker G) :
    letI : ∀ l, Fintype ↥(b.leaf.L l) := b.leaf.fin
    letI : ∀ l, Nonempty ↥(b.leaf.L l) := b.leaf.ne
    let A := Erdos366.RingGate.actual s hb δ hδ
    ∀ p, matrixRead T.series tag t A b.leaf.M b.leaf.L m h p →
      |Erdos366.ReplaceGate.charge (Erdos366.TwoCuts.actual T b.B b.body)
        (fun _ y => Erdos366.RingGate.reduction A m (b.out y)) h - p| ≤
        Erdos366.PacketFamily.budget Unit t G T := by
  let : ∀ l, Fintype ↥(b.leaf.L l) := b.leaf.fin
  let : ∀ l, Nonempty ↥(b.leaf.L l) := b.leaf.ne
  intro A p raw
  obtain ⟨e,he,iso⟩ := lettersIso1536 b T
  unfold matrixRead at raw
  have read := replay_quote iso raw
  obtain ⟨replay,sh⟩ := (side_of_formed b.valid).2.2 T
  obtain ⟨_,_,data⟩ := sh ()
  let φ := Erdos366.RingGate.reduction A m
  let w : ∀ _ : T.ι, b.Y → Batch (localData A) m := fun _ y => φ (b.out y)
  have ty : (Erdos366.TwoCuts.actual T b.B b.body).Typed (rootSector t) w :=
    data.1.mono (fun _ h => h.post φ)
  have match₁ : Erdos366.TapPrice.Matches (Erdos366.TwoCuts.actual T b.B b.body)
      Erdos366.ShadowAngles.ambient (times (fun _ => Batch (localData A) m))
      (fun n (_ : T.ι) => φ ∘ (Erdos366.ShadowProduct.table (Erdos366.MarkerFee.batch_positive G) δ (Erdos366.ShadowField.frame E) ∘ leaf_map b.leaf n ∘ b.back)) t h w :=
    data.2.2.2 (F := fun _ => Batch (localData A) m) (fun _ => φ) h hh top
  have eq : (fun n (_ : T.ι) => φ ∘
        (Erdos366.ShadowProduct.table (Erdos366.MarkerFee.batch_positive G) δ (Erdos366.ShadowField.frame E) ∘ leaf_map b.leaf n ∘ b.back)) =
      (fun n (_ : T.ι) y => φ (transformed A b.leaf.M b.leaf.L n (e (b.back y) n))) := by
    funext n i y
    rw [he]
    exact congrArg φ (Erdos366.ImageGate.matrix_read (δ := δ) (M := b.leaf.M)
      hb (b.leaf.f (b.back y)) n)
  rw [eq] at match₁
  have err := replayPrice1536 read replay dep ty match₁
  change |Erdos366.ReplaceGate.charge (Erdos366.TwoCuts.actual T b.B b.body) w h + 0 - p| ≤ _ at err
  rwa [add_zero] at err

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lettersIso1536
#print axioms Erdos366.Skeleton.Neutral.cellPrice1536
