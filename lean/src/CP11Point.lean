import CP11Bills

namespace Erdos366.ReturnGate
noncomputable section
open Erdos366.LinearGate Erdos366.ReadingGate Erdos366.BaseChange Erdos366.DualGate
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 4200000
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
open Erdos366.MarkerGate Erdos366.JointCost

variable {E β K : Type} [Field E] [NumberField E] [Fintype β] [Fintype K]

/-- Error for the positive-scale comparison, before the place and dilation averages. -/
def loss (G n : ℕ) (C B η ε : ℝ) : ℝ :=
  (G:ℝ)^(4*n) * Real.exp (-(G:ℝ)/2) + 2*(G:ℝ)^(-C) + B^2 * G * marker G * (η+2*ε)

/-- Endpoint data for one pair. Its three final real indices are computed,
not freely chosen. The upper index is the full-table price plus the marker budget.
No inequality between the bills occurs in this definition. -/
inductive Paired (tag : β → Sector) (R₀ : K → List (Entry β E)) (R : List (Entry β E))
    (c : β → ℝ) (G n : ℕ) (M ξ ε C B η : ℝ) : ℝ → ℝ → ℝ → ℝ → Prop where
  | intro {v₀ : FinPlace E} {L : ScaledModel v₀ ξ}
    {P Q : L.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Γ : Ctx L.series P} {Δ : Ctx L.series Q}
    {m : β → Multiplier E} {δ : 𝓞 E} {I : Sector} {t : Tree β Unit}
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l)))))
    {U V : L.ι → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    {Θ : Ctx L.series U} {Ξ : Ctx L.series V}
    {j : ∀ i, U i → P i} {b : ∀ i, V i → P i × Box K (batch G) (fun l => Residue (m l))}
    {r : ∀ i, Q i → U i × Box K (batch G) (fun l => Residue (m l))}
    {v : ∀ i, Q i → V i}
    (acc : Account K t G 1 C tag (fun l => Residue (m l)) Θ Δ r)
    (ch : Charges K t G 1 C Ξ Δ v)
    (sq : ∀ᶠ i in L.U, Prod.map (j i) id ∘ r i = b i ∘ v i)
    (ek : (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l)))).Ext Δ (fun i => b i ∘ v i))
    {y : K → ∀ i, U i → Extension (batch G) δ}
    {z : K → ∀ i, V i → Extension (batch G) δ} {h : ℝ}
    (dec : Decodes L Γ K G tag m new R c ε)
    {A₀ : ℝ}
    (paid : Restores L Γ K G tag m old new R c ε M n A₀)
    (recover : Images L Γ Δ K G tag t m δ new (fun i => b i ∘ v i)
      (fun a i => y a i ∘ Prod.fst ∘ r i) (fun a i => z a i ∘ v i) R c ε h)
    (height : testTop G ≤ h)
    (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (ej : Γ.Ext Θ j)
    (eb : (Γ.prod (zeroDigits L.series K (batch G) tag (fun l => Residue (m l)))).Ext Ξ b)
    (hy : ∀ a, ∃ x, Shadow Θ I x t h (y a)) (hz : ∀ a, ∃ x, Shadow Ξ I x t h (z a))
    (step : Step v₀ ξ G R c ε M m) (top : ∀ s ∈ R, s.height = marker G)
    (num : (R.length:ℝ) ≤ B*G)
    (wt : ∀ s ∈ R, (tag s.leaf).mass ≤ (rootSector t).mass * B)
    (period : ∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log v₀.resPrime.val + η)
    (growth : Growth n G v₀.resPrime.val (rootSector t).mass tag ε R₀)
    (sizeOrder : List K) (all : ∀ a, a ∈ sizeOrder) (size : sizeOrder.length = Fintype.card K)
    {Λ : Type} {A : Λ → Type} [∀ l, AddCommGroup (A l)] [∀ l, Module (𝓞 E) (A l)]
    (ok : ∀ l, Admits (A l)) (good : ∀ l, Allowed v₀.resPrime.val (A l))
    (φ : ∀ l, (K → Extension (batch G) δ) →ₗ[𝓞 E] A l)
    (d : Λ → ℝ) (hd : ∀ l, 0 ≤ d l ∧ d l ≤ testTop G) (l : List Λ) :
    Paired tag R₀ R c G n M ξ ε C B η (rootSector t).mass
      (Asymptotic.st (billOf L.series (A := fun w _ => A w) (fun w _ => (φ w).toAddMonoidHom) d
        (l.map Sum.inr ++ ((schedule L old c ε R₀ [] sizeOrder).map (along j)).map Sum.inl)
        Θ (fun _ => id) (fun i w a => y a i w)))
      (Asymptotic.st (billOf L.series (A := fun w _ => A w) (fun w _ => (φ w).toAddMonoidHom) d
        (l.map Sum.inr ++ ((schedule L new c ε R₀ R sizeOrder).map (along b)).map Sum.inl)
        Ξ (fun _ => id) (fun i w a => z a i w)))
      ((rootSector t).width (fun _ => testTop G) * Real.log (outputs z).ncard +
        (sizeOrder.map fun k => capacity (batch G) tag ε (R₀ k ++ R)).sum)

/-- Direct specialization to the real values of both separate lists. -/
theorem pointwise {tag : β → Sector} {R₀ : K → List (Entry β E)} {R : List (Entry β E)}
    {c : β → ℝ} {G n : ℕ} {M ξ ε C B η ω w w' H : ℝ}
    (h : Paired tag R₀ R c G n M ξ ε C B η ω w w' H)
    (he : 0 ≤ ε) (hn : 0 ≤ η) (hw : 0 < ω) (hb : 0 ≤ B)
    (pos : 0 < (Fintype.card K:ℝ) * batch G * ω) :
    0 ≤ w ∧ 0 ≤ w' ∧ w' ≤ H ∧
      (w - ∑ a, capacity (batch G) tag ε (R₀ a)) / ((Fintype.card K:ℝ) * batch G * ω) ≤
      (w' - ∑ a, capacity (batch G) tag ε (R₀ a ++ R)) /
        ((Fintype.card K:ℝ) * batch G * ω) + loss G n C B η ε := by
  cases h with
  | @intro v₀ L P Q _ _ _ _ Γ Δ m δ I t old new U V _ _ _ _ Θ Ξ j b r v acc ch sq ek y z h
      dec A₀ paid recover height sep ej eb hy hz step top num wt period growth order all size
      Λ A _ _ ok good φ d hd l =>
    have left := real_bill old ej step.2.2.2.1 he R₀ [] order hy
      (fun a => (φ a).toAddMonoidHom) ok d (fun a => (hd a).2) l
    have right := real_bill new eb step.2.2.2.1 he R₀ R order hz
      (fun a => (φ a).toAddMonoidHom) ok d (fun a => (hd a).2) l
    have raw := separate_cost old new acc ch sq ek dec paid recover height R₀ sep order all ok good φ d hd l
    exact ⟨left.2.1,right.2.1,right.2.2,net (C := C) tag R₀ order size step top he hn hw hb
      num wt period growth left.1 right.1 pos raw⟩

end
end Erdos366.ReturnGate
