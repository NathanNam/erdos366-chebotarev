import CH77Final
namespace Erdos366.TableGate
noncomputable section
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 6500000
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
variable {β : Type}
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
variable {G D : ℕ} [Fintype β]
variable {Z : Type} [Fintype Z]

/-- All choices in one width of the persistent construction. Keep the
lengths, basis domain and finite output together when a width is repeated. -/
structure Page (E : Type) [Field E] [NumberField E] (Z : Type) (G : ℕ) (tag : β → Sector) where
  L : β → Set (Fin (batch G) → 𝓞 E)
  n : β → Z → ℕ
  fi : ∀ i, Fintype ↥(L i)
  ne : ∀ i, Nonempty ↥(L i)
  Y : Type
  fy : Fintype Y
  ny : Nonempty Y
  V : Env Y
  p : Path (background (fun i => ↥(L i)) tag) V
  o : Y → Vec (Fin (batch G) × Index E)
  r : Design

/-- The full body of Persistent at the chosen witnesses. -/
def Recorded (P : WindowPrice.System F) (a : ℝ) (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (I : Sector) (t : Tree β Unit) (tag : β → Sector) (size : ℝ) (n : Z → ℕ) (w : ℝ)
    (q : Page E Z G tag) : Prop :=
  let L := q.L
  letI : ∀ l, Fintype ↥(L l) := q.fi
  letI : ∀ l, Nonempty ↥(L l) := q.ne
  let Y := q.Y
  letI : Fintype Y := q.fy
  letI : Nonempty Y := q.ny
  let V := q.V
  let p := q.p
  let r := q.r
  let v := q.o
  let x := Erdos366.ImageGate.inputs M L
  let basis := table A.pos A.delta (frame E)
  let op : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates basis
  Form I (slack G) (cap t G) op x t p v ∧ Layout I (slack G) (cap t G) op r x t p v ∧
  V.Typed (rootSector t) v ∧
  (∀ y i (σ : E →+* ℂ), ‖σ (frame E (fun j => v y (i,j)))‖ ≤ exp size) ∧
  Priced (slack G) (cap t G) x t p v ∧
  (∃ n, Fits v n ∧ ∀ y y', Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y) =
    Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y') → v y = v y') ∧

  (∀ {K : Type} [Field K] [NumberField K] {place : FinPlace K} {κ : ℝ}
    (model : ScaledModel place κ) {W : model.ι → Type}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (Ξ : Ctx model.series W) (j : ∀ i, W i → Code L),
    ((letters model.series tag (fun n => ↥(L n))).Ext Ξ j ∨
      (∀ l m, Ξ.Typed (tag l) (X := fun _ => 𝓞 E) (fun i x => (j i x l).val m) ∧
        Ξ.At (X := fun _ => 𝓞 E) 0 (fun i x => (j i x l).val m))) →
    Charged A M p I r t v Ξ j D) ∧
  Scales p I op r x t v D (finrank ℚ E) G ∧
  ∀ (place : FinPlace F) (model : ScaledModel place 0), model.testPrice.SameTaps P.C →
    let Γ := letters model.series tag (fun l => ↥(L l))
    ∃ k : ∀ i, Copy (Γ.A i) Y,
      Same p (fun _ => id) Γ k I (slack G) (cap t G) op r x t v ∧
      ∃ Δ : Ctx model.series (fun i => (k i).V),
        Estimate p Γ k x t v (fun _ => 1) (cap t G) (slack G) (fun _ => id) Δ ∧
        (∀ C : ℝ, Ready D (finrank ℚ E) G C → Within p Γ k Δ (fun _ => 1) t G C) ∧
        LiteralRates D (finrank ℚ E) G 1 p I op x t v Γ (fun _ => id) k Δ ∧
        ImageRates A D M I t v Γ (fun _ => id) k Δ 1 ∧
        ZeroTap (rootSector t) Δ (fun i => v ∘ (k i).top) ∧
        ∀ h : ℝ, 0 ≤ h → h ≤ marker G →
          let y := fun i => v ∘ (k i).top
          let q := Erdos366.ReplaceGate.charge Δ (fun i z =>
            Erdos366.RingGate.reduction A n (basis (y i z))) h
          let l := toll Δ y h
          Erdos366.Literal.charge (one_tap model.series (fun i => (k i).V) h) Δ (fun _ => id) y = l ∧
          q ≤ l ∧ Compared (batch G) (rootSector t) (h*finrank ℚ E*w) ((G:ℝ)^(-a)) q l


/-- Forgetting the chosen witnesses gives exactly the earlier property. -/
theorem recover {P : WindowPrice.System F} {a : ℝ} {A : Sites (𝓞 E) Z (batch G)}
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)}
    {I : Sector} {t : Tree β Unit} {tag : β → Sector} {size w : ℝ} {n : Z → ℕ}
    {q : Page E Z G tag} (ok : Recorded P a A D M I t tag size n w q) :
    letI : ∀ l, Fintype ↥(q.L l) := q.fi
    letI : ∀ l, Nonempty ↥(q.L l) := q.ne
    Erdos366.UnderMarkers.Persistent P a A D M q.L I t tag size n w := by
  exact ⟨q.Y,q.fy,q.ny,q.V,q.p,q.o,q.r,ok⟩

end
end Erdos366.TableGate
