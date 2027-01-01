import BV78Scale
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
  {X Y ι R : Type} [Fintype Y] [Nonempty Y]
  [Fintype ι] [DecidableEq ι] [Ring R] {U : Env X} {V : Env Y}
  {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
  {f : ∀ i, P i → X} {k : ∀ i, Copy (Γ.A i) Y} {p : Path U V} {I : Sector}
  {x : β → X → Vec ι} {v : Y → Vec ι} {t : Tree β Unit} {G : ℕ} {r : Design}

/-- The input is evaluated on the original assignment pulled back by
the extension. No top-of-path proxy occurs in this predicate. -/
def Through (W : World T) (I : Sector) (t : Tree β Unit)
    (a : β → W.Val (fun _ => R)) (z : W.Val (fun _ => R)) (h : ℝ) :=
  ∀ {L : α → Type} [∀ i, Finite (L i)] [∀ i, Ring (L i)] (φ : ∀ i, R →+* L i),
    Comparison W I (fun _ _ => AddMonoidHom.mul)
      (fun n i w => φ i (a n i w)) t (fun i w => φ i (z i w)) h

/-- The compatibility square is available only on a large set. Its
conclusion places the actual leaf tuple in the comparison. -/
theorem read_inputs [Countable α] (free : ∀ i, u ≠ pure i)
    (basis : Vec ι ≃+ R)
    (sq : Same p f Γ k I (slack G) (cap t G) (fun _ : Unit => coordinates basis) r x t v)
    (Δ : Ctx T (fun i => (k i).V)) {s : ℝ}
    (bound : ∀ {L : α → Type} [∀ i, Finite (L i)] [∀ i, Ring (L i)] (φ : ∀ i, R →+* L i),
      let W := canonical Δ
      let w := sample Δ (fun i => (k i).top)
      let m : Unit → ∀ i, L i →+ L i →+ L i := fun _ _ => AddMonoidHom.mul
      let y := fun n => image W (backVal W p w) (reduced basis φ) (x n)
      Covers W I m y (s*cap t G) t (image W w (reduced basis φ) v) ∧
      ∀ z, Realizes W I m y t z → W.At (up (s*marker G)) (image W w (reduced basis φ) v - z)) :
    Through (canonical Δ) I t
      (fun n => sample Δ (fun i => basis ∘ x n ∘ f i ∘ (k i).run.back))
      (sample Δ (fun i => basis ∘ v ∘ (k i).top)) (s*marker G) := by
  intro L _ _ φ
  refine compare_inputs free ?_ (bound φ).1 (bound φ).2
  intro n
  filter_upwards [sq] with i e
  funext w
  exact congrArg (fun y => φ i (basis (x n y)))
    (congrFun e.1.over (Internal.World.generic Δ i w))

open Erdos366.RingGate
open Erdos366.AgreeGate (Batch)

variable {E : Type} [Field E] [NumberField E] {b : ℕ} {δ : 𝓞 E}
  {M : β → Matrix (Fin b) (Fin b) (𝓞 E)} {L : β → Set (Fin b → 𝓞 E)}

/-- In the integral basis, the port reads the element of O[T]/(T^b-δ)
whose coefficients are exactly the matrix times the selected letter. -/
theorem matrix_read (hb : 0 < b) (a : ∀ l, ↥(L l)) (n : β) :
    table hb δ (frame E)
      (ports (A := fun l => ↥(L l))
        (fun l z (ij : Fin b × Index E) =>
          (frame E).symm ((M l).mulVec z.val ij.1) ij.2) n a) =
    vector b δ ((M n).mulVec (a n).val) := by
  change vector b δ (fun i => frame E ((frame E).symm ((M n).mulVec (a n).val i))) = _
  simp only [AddEquiv.apply_symm_apply]

/-- Every variable family of lengths is allowed, including the
full root length and any of the independent leaf lengths. -/
def Digits {Z : Type} [Fintype Z] (A : Sites (𝓞 E) Z b)
    (M : β → Matrix (Fin b) (Fin b) (𝓞 E)) (L : β → Set (Fin b → 𝓞 E))
    (W : World T) (I : Sector) (t : Tree β Unit)
    (a : W.Val (fun _ => ∀ l, ↥(L l))) (z : W.Val (fun _ => globalRing A)) (h : ℝ) :=
  ∀ d : α → Z → ℕ, Comparison (G := fun i => Batch (localData A) (d i))
    W I (fun _ _ => AddMonoidHom.mul)
    (fun n i w => digitsAt A M L (fun _ => d i) n (a i w n)) t
    (fun i w => reduction A (d i) (z i w)) h

omit [NumberField E] in
theorem place_read {Z : Type} [Fintype Z] (A : Sites (𝓞 E) Z b)
    {W : World T} {a : W.Val (fun _ => ∀ l, ↥(L l))} {z : W.Val (fun _ => globalRing A)}
    {h : ℝ}
    (hφ : Through W I t (fun n i w => transformed A M L n (a i w n)) z h) :
    Digits A M L W I t a z h := by
  intro d
  have eq : (fun n i w => digitsAt A M L (fun _ => d i) n (a i w n)) =
      (fun n i w => reduction A (d i) (transformed A M L n (a i w n))) := by
    funext n i w
    exact local_eq_global A M L n _
  rw [eq]
  exact hφ (fun i => reduction A (d i))

end
end Erdos366.ImageGate
