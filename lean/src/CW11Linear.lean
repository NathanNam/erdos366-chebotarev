import CW11Recode

namespace Erdos366.DigitLifts

/- Adapted from linear711/CO11Change.lean, 1–82. -/
noncomputable section
open Erdos366.LinearGate
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology


open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open Erdos366.MixedGate
open Erdos366.RemovalGate



open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β] [Fintype K]
    {G : ℕ} {tag : β → Sector} {m : β → Multiplier E}
    {v₀ : FinPlace E} {ξ : ℝ} {L : ScaledModel v₀ ξ} 
    {P Q : L.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx L.series P} {Δ : Ctx L.series Q}
    {δ : 𝓞 E} {I : Sector} {t : Tree β Unit}

/-- The new and old shadows may have different projection paths. Equality
of their old coordinates is only required on the ultrafilter. -/
theorem affine_signal {a : K} (old : LeafData E G tag Γ)
    (new : LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l))))) (ex : Enlarged m a old new)
    {j : ∀ i, Q i → P i} {k : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))}
    (eq : ∀ᶠ i in L.U, ∀ w, j i w = (k i w).1)
    (tap : Δ.At (X := fun _ => Box K (batch G) (fun l => Residue (m l)))
      (fun _ => up (marker G)) (fun i w => (k i w).2))
    (hb : 0 < batch G) (δ : 𝓞 E) (l : β) :
    let B := table hb δ (frame E)
    Δ.At (X := fun _ => Extension (batch G) δ) (fun _ => up (marker G))
      (fun i w => signals B new l i (k i w) -
        base (batch G) δ (m l).value * signals B old l i (j i w)) := by
  intro B
  let dig := fun d : Box K (batch G) (fun l => Residue (m l)) =>
    fun u => boundedDigit (m l) (d a l u)
  apply (tap.map fun _ d => vector (batch G) δ ((old.M l).mulVec (dig d))).congr
  filter_upwards [eq] with i hi
  funext w
  have fix : (new.f i (k i w) l).val =
      (m l).value • (old.f i (j i w) l).val + dig (k i w).2 := by
    funext u
    rw [hi w]
    exact ex.2.2 i _ l u
  dsimp only [B]
  rw [signal_value new,signal_value old,fix,ex.1,vector_affine,add_sub_cancel_left]

end

/- Adapted from linear711/CO11Packet.lean, 1–81. -/
noncomputable section
open Erdos366.LinearGate
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology


open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open Erdos366.MixedGate
open Erdos366.RemovalGate



open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β] [Fintype K]
    {G : ℕ} {tag : β → Sector} {m : β → Multiplier E}
    {v₀ : FinPlace E} {ξ : ℝ} {L : ScaledModel v₀ ξ} 
    {P Q : L.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx L.series P} {Δ : Ctx L.series Q}
    {δ : 𝓞 E} {I : Sector} {t : Tree β Unit}

theorem packet_images {a : K} (old : LeafData E G tag Γ)
    (new : LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l))))) (ex : Enlarged m a old new)
    {j : ∀ i, Q i → P i} {k : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))}
    (ej : Γ.Ext Δ j)
    (ek : (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l)))).Ext Δ k)
    (eq : ∀ᶠ i in L.U, ∀ w, j i w = (k i w).1)
    (tap : Δ.At (X := fun _ => Box K (batch G) (fun l => Residue (m l)))
      (fun _ => up (marker G)) (fun i w => (k i w).2))
    (hb : 0 < batch G) (δ : 𝓞 E) (lab : labels tag t) (ht : Ordered I t)
    {co : L.ι → ℝ} (hd : Tendsto co (L.U : Filter L.ι) atTop)
    {y z : ∀ i, Q i → Extension (batch G) δ} {h r : ℝ}
    (oy : Shadow Δ I (fun n i => signals (table hb δ (frame E)) old n i ∘ j i) t h y)
    (nz : Shadow Δ I (fun n i => signals (table hb δ (frame E)) new n i ∘ k i) t h z)
    (hr : 0 ≤ r) (rh : r ≤ h) (bd : r*3^depth t ≤ marker G) :
    Δ.At (X := fun _ => Extension (batch G) δ) (fun _ => up r)
      (fun i b => z i b - weight (fun l => (m l).value) t • y i b) := by
  let p := fun l => (m l).value
  have dif := literal (table hb δ (frame E)) hd (base (batch G) δ ∘ p) ht
    (signal_stocks old ej hb δ lab) (signal_stocks new ek hb δ lab)
    (affine_signal old new ex eq tap hb δ) oy nz hr rh bd
  rw [weight_map] at dif
  simp only [Algebra.smul_def]
  exact dif

end

/- Adapted from linear711/CO11Joint.lean, 1–89. -/
noncomputable section
open Erdos366.LinearGate
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology


open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open Erdos366.MixedGate
open Erdos366.RemovalGate



open Erdos366.RegisterGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β] [Fintype K]
    {G : ℕ} {tag : β → Sector} {m : β → Multiplier E}
    {v₀ : FinPlace E} {ξ : ℝ} {L : ScaledModel v₀ ξ} 
    {P Q : L.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx L.series P} {Δ : Ctx L.series Q}
    {δ : 𝓞 E} {I : Sector} {t : Tree β Unit}
variable {R : List (Entry β E)} {M ε : ℝ} {c : β → ℝ}

/-- Apply both shadow comparisons after the same extension. No term evaluation
and no supplied test is needed in the hypotheses of the digit decoder. -/
theorem mixed_images (step : Step v₀ ξ G R c ε M m)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l))))) (ex : ∀ a, Enlarged m a (old a) (new a))
    (dec : Decodes L Γ K G tag m new R c ε)
    {j : ∀ i, Q i → P i} {k : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))}
    (ej : Γ.Ext Δ j)
    (ek : (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l)))).Ext Δ k)
    (eq : ∀ᶠ i in L.U, ∀ w, j i w = (k i w).1)
    (hb : 0 < batch G) (δ : 𝓞 E) (lab : labels tag t) (ht : Ordered I t)
    {co : L.ι → ℝ} (hd : Tendsto co (L.U : Filter L.ι) atTop)
    {y z : K → ∀ i, Q i → Extension (batch G) δ} {h : ℝ}
    (oy : ∀ a, Shadow Δ I (fun n i => signals (table hb δ (frame E)) (old a) n i ∘ j i)
      t h (y a))
    (nz : ∀ a, Shadow Δ I (fun n i => signals (table hb δ (frame E)) (new a) n i ∘ k i)
      t h (z a))
    (lim : testTop G * 3^depth t ≤ marker G) :
    Images L Γ Δ K G tag t m δ new k y z R c ε h := by
  intro D _ _ Ω f e R₀ order all sup r hr top rh
  have ld := queue_loaded (Z := L) (Δ := Ω) (R := R) (c := c) (ε := ε)
    new R₀ order all (fun i => k i ∘ f i) sup
  have tap := Ctx.supplies_tap.mp (dec Ω _ (ek.trans e) R₀ ld)
  have comm : ∀ᶠ i in L.U, ∀ b, j i (f i b) = (k i (f i b)).1 :=
    eq.mono fun i hi b => hi (f i b)
  apply all_maps (fun l => (m l).value) (prime_factor step)
  intro a
  exact packet_images (old a) (new a) (ex a) (ej.trans e) (ek.trans e) comm tap
    hb δ lab ht hd (keep_shadow (oy a) e) (keep_shadow (nz a) e) hr rh
    ((mul_le_mul_of_nonneg_right top (by positivity)).trans lim)

end

end Erdos366.DigitLifts
