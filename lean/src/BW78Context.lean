import BW78Read
namespace Erdos366.BillGate
noncomputable section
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
variable {β : Type}
open Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} {α : Type} {u : Ultrafilter α} {T : Series u}
  {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  {Y : Type} [Fintype Y] [Nonempty Y] {V : Env Y} {I : Sector}

variable {L : β → Set (Fin (batch G) → 𝓞 E)}
  {U : Env (Code L)} {r : Design}
  {p : Path U V} {v : Y → Vec (Fin (batch G) × Index E)}
  {t : Tree β Unit} {Γ : Ctx T P} {f : ∀ i, P i → Code L}

/-- The input maps for the old term are evaluated before adjoining the
shadow, at the original letters of the starting assignment. -/
def ImageRates (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (I : Sector) (t : Tree β Unit) (v : Y → Vec (Fin (batch G) × Index E))
    (Γ : Ctx T P) (f : ∀ i, P i → Code L) (k : ∀ i, Copy (Γ.A i) Y)
    (Δ : Ctx T (fun i => (k i).V)) (s : ℝ) :=
  ∀ {B : α → Type} [∀ i, Finite (B i)] [∀ i, Ring (B i)] (φ : ∀ i, globalRing A →+* B i),
    Rates D (finrank ℚ E) G s Γ Δ (fun i => (k i).run.back) I (fun _ _ => AddMonoidHom.mul)
      (fun n i w => φ i (transformed A M L n (f i w n))) t
      (fun i w => φ i (table A.pos A.delta (frame E) (v ((k i).top w))))

def PlaceRates (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (I : Sector) (t : Tree β Unit) (v : Y → Vec (Fin (batch G) × Index E))
    (Γ : Ctx T P) (f : ∀ i, P i → Code L) (k : ∀ i, Copy (Γ.A i) Y)
    (Δ : Ctx T (fun i => (k i).V)) (s : ℝ) :=
  ∀ d : α → Z → ℕ, Rates (B := fun i => Erdos366.AgreeGate.Batch (localData A) (d i))
    D (finrank ℚ E) G s Γ Δ (fun i => (k i).run.back) I (fun _ _ => AddMonoidHom.mul)
    (fun n i w => digitsAt A M L (fun _ => d i) n (f i w n)) t
    (fun i w => Erdos366.RingGate.reduction A (d i)
      (table A.pos A.delta (frame E) (v ((k i).top w))))

omit [Fintype Y] [Nonempty Y] in
theorem at_places (A : Sites (𝓞 E) Z (batch G))
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)}
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)} {s : ℝ}
    (h : ImageRates A D M I t v Γ f k Δ s) : PlaceRates A D M I t v Γ f k Δ s := by
  intro d
  have eq : (fun n i w => digitsAt A M L (fun _ => d i) n (f i w n)) =
      (fun n i w => Erdos366.RingGate.reduction A (d i) (transformed A M L n (f i w n))) := by
    funext n i w
    exact local_eq_global A M L n _
  rw [eq]
  exact h (fun i => Erdos366.RingGate.reduction A (d i))

/-- The extension is chosen before the ring, lengths, height, schedule,
and error exponent. Both comparison and charge refer to it. -/
def Charged (A : Sites (𝓞 E) Z (batch G))
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (p : Path U V) (I : Sector) (r : Design) (t : Tree β Unit)
    (v : Y → Vec (Fin (batch G) × Index E)) (Γ : Ctx T P) (f : ∀ i, P i → Code L) (D : ℕ) :=
  let x := Erdos366.ImageGate.inputs M L
  let B := table A.pos A.delta (frame E)
  let F : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates B
  ∃ k : ∀ i, Copy (Γ.A i) Y, Same p f Γ k I (slack G) (cap t G) F r x t v ∧
  ∀ s : ℝ, 0 ≤ s → ∃ Δ : Ctx T (fun i => (k i).V),
    Estimate p Γ k x t v (fun _ => s) (cap t G) (slack G) f Δ ∧
    (∀ C : ℝ, Ready D (finrank ℚ E) G C → Within p Γ k Δ (fun _ => s) t G C) ∧
    let W := canonical Δ
    let a := sample Δ (fun i => f i ∘ (k i).run.back)
    let z := sample Δ (fun i => B ∘ v ∘ (k i).top)
    Through W I t (fun n i w => transformed A M L n (a i w n)) z (s*marker G) ∧
    Erdos366.ImageGate.Digits A M L W I t a z (s*marker G) ∧
    LiteralRates D (finrank ℚ E) G s p I F x t v Γ f k Δ ∧
    ImageRates A D M I t v Γ f k Δ s ∧
    PlaceRates A D M I t v Γ f k Δ s

theorem charge_install [Fintype β] [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    [Countable α] (free : ∀ i, u ≠ pure i)
    (A : Sites (𝓞 E) Z (batch G))
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (hg : 4 ≤ log G) (hd : depth t ≤ D) (hj : Centered (radius G) (rootSector t))
    (ht : Ordered I t) {a₀ : β → ℝ}
    (hx : Inputs U (Erdos366.ImageGate.inputs M L) a₀ t)
    (la : Layout I (slack G) (cap t G) (fun _ => coordinates (table A.pos A.delta (frame E)))
      r (Erdos366.ImageGate.inputs M L) t p v)
    (lc : Γ.Local (fun _ => U) f) (sup : Supplied Γ f (Erdos366.ImageGate.inputs M L) t)
    (z : AtZero Γ f ∨ Determines (Erdos366.ImageGate.inputs M L) t)
    (h : Installed A M p I r t v Γ f D) :
    Charged A M p I r t v Γ f D := by
  have hk : Fintype.card (Fin (batch G) × Index E) = batch G * finrank ℚ E := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact congrArg (batch G * ·)
      ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E))
  obtain ⟨k,b,go⟩ := h
  refine ⟨k,b,fun s hs => ?_⟩
  obtain ⟨Δ,c,w,all,loc⟩ := go s hs
  let B := table A.pos A.delta (frame E)
  obtain ⟨lit,priced⟩ := read_prices free B finrank_pos A.pos hg hd hj hk ht hx la b lc sup z hs c
  have rφ : ImageRates A D M I t v Γ f k Δ s := by
    intro R _ _ φ
    have fe : Erdos366.TapPrice.inputs (reduced B φ) (Erdos366.ImageGate.inputs M L) f =
        (fun n i w => φ i (transformed A M L n (f i w n))) := by
      funext n i w
      exact congrArg (φ i) (matrix_read (δ := A.delta) (M := M) A.pos (f i w) n)
    have rate := priced φ
    rw [fe] at rate
    exact rate
  exact ⟨Δ,c,w,all,loc,lit,rφ,at_places A rφ⟩

end
end Erdos366.BillGate
