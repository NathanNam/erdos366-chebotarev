import BY78Budget
import BY78Zero
namespace Erdos366.LiteralGate
noncomputable section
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

variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} [Fintype β]


open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {F : Type} [Field F] [NumberField F]

/-- The quotient and the literal tap are charged on this very same extension. -/
def Saturated (P : WindowPrice.System F) (a : ℝ) (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    (I : Sector) (t : Tree β Unit) (tag : β → Sector) (size : ℝ) (n : Z → ℕ) (w : ℝ) :=
  let U := background (fun n => ↥(L n)) tag
  let x := Erdos366.ImageGate.inputs M L
  let basis := table A.pos A.delta (frame E)
  let op : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates basis
  ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
    (v : Y → Vec (Fin (batch G) × Index E)) (r : Design),
    Form I (slack G) (cap t G) op x t p v ∧ Layout I (slack G) (cap t G) op r x t p v ∧
    V.Typed (rootSector t) v ∧
    (∀ y i (σ : E →+* ℂ), ‖σ (frame E (fun j => v y (i,j)))‖ ≤ exp size) ∧
    Priced (slack G) (cap t G) x t p v ∧
    (∃ n, Fits v n ∧ ∀ y y', Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y) =
      Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y') → v y = v y') ∧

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

theorem on_table {P : WindowPrice.System F}
    {A : Sites (𝓞 E) Z (batch G)}
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)}
    {L : β → Set (Fin (batch G) → 𝓞 E)} [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    {tag : β → Sector} {I : Sector} {t : Tree β Unit} {size w : ℝ} {n : Z → ℕ}
    {a : ℝ} (hg : 4 ≤ log G) (hd : depth t ≤ D)
    (hj : Centered (radius G) (rootSector t)) (ht : Ordered I t)
    (tagged : labels tag t) (win : Leaves (fun J _ => J.mass ≤ (rootSector t).mass) t)
    (sep : Separate t) (lp : ∀ i, LogPrices E (share t i * w) (log G) (L i))
    (pkg : Lower P a A D M L I t tag size n w) :
    Saturated P a A D M L I t tag size n w := by
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,run⟩ := pkg
  let g := fun l (a : ↥(L l)) (ij : Fin (batch G) × Index E) =>
    (frame E).symm ((M l).mulVec a.val ij.1) ij.2
  obtain ⟨a₀,hg'⟩ := finite_bounds g
  have hx := tagged_inputs tagged g hg'
  have hk : Fintype.card (Fin (batch G) × Index E) = batch G * finrank ℚ E := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact congrArg (batch G * ·)
      ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E))
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,all_scales finrank_pos hg hd hj hk ht hx la,?_⟩
  intro place model agree Γ
  obtain ⟨k,b,Δ,st,wit,lit,im,go⟩ := run place model agree
  refine ⟨k,b,Δ,st,wit,lit,im,zero_of_estimate st,?_⟩
  intro h hh top y q l
  let ρ := fun u => Erdos366.RingGate.reduction A n (table A.pos A.delta (frame E) u)
  obtain ⟨nonneg,le⟩ := reduce_price Δ y ρ h
  obtain ⟨_,fit',_⟩ := fit
  have upper := installed_upper (g := g) (tag := tag) (T := model.series)
    hg ht tagged win (price_sum sep lp) la b st fit' hh top
  exact ⟨full_price Δ y h,le,sandwich A.pos nonneg le (go h hh top) upper⟩

end
end Erdos366.LiteralGate
