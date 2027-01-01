import BV78Read
namespace Erdos366.ImageGate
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

variable {β : Type}
open Erdos366.SameGate

open Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} {α : Type} {u : Ultrafilter α} {T : Series u}
  {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  {Y : Type} [Fintype Y] [Nonempty Y] {V : Env Y} {I : Sector}

abbrev Code (L : β → Set (Fin (batch G) → 𝓞 E)) := ∀ l, ↥(L l)

def inputs (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) :=
  ports (A := fun l => ↥(L l))
    (fun l a (ij : Fin (batch G) × Index E) =>
      (frame E).symm ((M l).mulVec a.val ij.1) ij.2)

variable {L : β → Set (Fin (batch G) → 𝓞 E)}
  {U : Env (Code L)} {r : Design}
  {p : Path U V} {v : Y → Vec (Fin (batch G) × Index E)}
  {t : Tree β Unit} {Γ : Ctx T P} {f : ∀ i, P i → Code L}

/-- One copy before scaling. One extended context before choosing
any quotient, digit lengths, or accuracy exponent. -/
def Installed (A : Sites (𝓞 E) Z (batch G))
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (p : Path U V) (I : Sector) (r : Design) (t : Tree β Unit)
    (v : Y → Vec (Fin (batch G) × Index E)) (Γ : Ctx T P) (f : ∀ i, P i → Code L) (D : ℕ) :=
  let x := inputs M L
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
    Digits A M L W I t a z (s*marker G)

/-- Remove the path proxy by the compatibility square. Then read
the actual letters in the residue product, at variable precision. -/
theorem install [Countable α] (free : ∀ i, u ≠ pure i)
    (A : Sites (𝓞 E) Z (batch G))
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (access :
      let basis := table A.pos A.delta (frame E)
      let x := inputs M L
      let F : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates basis
      UniformOver p I F r x t v Γ f D (finrank ℚ E) G ∧
      ∀ {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
        {s : ℝ}, 0 ≤ s → Estimate p Γ k x t v (fun _ => s) (cap t G) (slack G) f Δ →
      ∀ {R : α → Type} [∀ i, Finite (R i)] [∀ i, Ring (R i)] (φ : ∀ i, globalRing A →+* R i),
        let W := canonical Δ
        let w := sample Δ (fun i => (k i).top)
        let m : Unit → ∀ i, R i →+ R i →+ R i := fun _ _ => AddMonoidHom.mul
        let y := fun n => image W (backVal W p w) (reduced basis φ) (x n)
        Covers W I m y (s*cap t G) t (image W w (reduced basis φ) v) ∧
        ∀ z, Realizes W I m y t z → W.At (up (s*marker G)) (image W w (reduced basis φ) v - z)) :
    Installed A M p I r t v Γ f D := by
  obtain ⟨k,sq,go⟩ := access.1
  refine ⟨k,sq,fun s hs => ?_⟩
  obtain ⟨Δ,est,bill⟩ := go (fun _ => s) (Eventually.of_forall fun _ => hs)
  refine ⟨Δ,est,fun C h => (bill C h).1,?_⟩
  let basis := table A.pos A.delta (frame E)
  let a := sample Δ (fun i => f i ∘ (k i).run.back)
  have eq : (fun n => sample Δ (fun i => basis ∘ inputs M L n ∘ f i ∘ (k i).run.back)) =
      (fun n i w => transformed A M L n (a i w n)) := by
    funext n i w
    exact matrix_read (δ := A.delta) (M := M) A.pos (a i w) n
  have read : Through (canonical Δ) I t (fun n i w => transformed A M L n (a i w n))
      (sample Δ (fun i => basis ∘ v ∘ (k i).top)) (s*marker G) := by
    rw [← eq]
    intro R _ _ φ
    exact read_inputs free basis sq Δ (s := s) (fun morph => access.2 hs est morph) φ
  exact ⟨read,place_read A read⟩

end
end Erdos366.ImageGate
