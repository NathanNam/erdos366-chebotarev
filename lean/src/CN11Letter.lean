import CN11Price
namespace Erdos366.RestoreGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val
open Erdos366.MarkerGate Erdos366.RegisterGate
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.LeafScale
open Erdos366.RemovalGate Erdos366.ShadowGate
variable {β K : Type} [Fintype β] [Fintype K] {G : ℕ}
    {P Q : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {tag : β → Sector} {c : β → ℝ} {ε t : ℝ} {R : List (Entry β E)}

open Erdos366.RawLetters Erdos366.FreshGate Erdos366.Action

theorem letter {A : Z.ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {Λ : Ctx Z.series A} (old : LeafData E G tag Λ)
    {j : ∀ i, Q i → A i} (ext : Λ.Ext Δ j) (l : β) :
    Δ.Typed (tag l) (X := fun _ => ↥(old.L l)) (fun i w => old.f i (j i w) l) ∧
    Δ.At (X := fun _ => ↥(old.L l)) 0 (fun i w => old.f i (j i w) l) := by
  let _ : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite _
  let _ := old.fin
  let _ := old.ne
  have hz := old.zero
  unfold AtZero at hz
  exact (letters_iff (Γ := Δ) (A := fun l => ↥(old.L l)) (tag := tag)
    (f := fun i => old.f i ∘ j i)).mp ⟨old.loc.ext ext,hz.ext ext⟩ l

/-- One conjugated coordinate of an actual old letter in the canonical world. -/
def sample (old : LeafData E G tag Γ) (Δ : Ctx Z.series Q)
    (j : ∀ i, Q i → P i) (r : Entry β E) (k : Fin (batch G)) :
    (canonical Δ).Val (fun _ => 𝓞 E) :=
  fun i w => RingOfIntegers.mapRingHom r.aut.toRingHom
    ((old.f i (j i (Internal.World.generic Δ i w)) r.leaf).val k)

theorem sample_base (old : LeafData E G tag Γ) (j : ∀ i, Q i → P i)
    (ext : Γ.Ext Δ j) (r : Entry β E) (k : Fin (batch G)) :
    (canonical Δ).Typed (tag r.leaf) (sample old Δ j r k) ∧
    (canonical Δ).At 0 (sample old Δ j r k) := by
  have h := letter old ext r.leaf
  let a := fun x : ↥(old.L r.leaf) => RingOfIntegers.mapRingHom r.aut.toRingHom (x.val k)
  let x := fun i w => old.f i (j i w) r.leaf
  have ht := Internal.World.generic_typed (Γ := Δ) (X := fun _ => ↥(old.L r.leaf)) (x := x) h.1
  have hf := Internal.World.generic_at (Γ := Δ) (X := fun _ => ↥(old.L r.leaf)) (x := x) h.2
  exact ⟨ht.map (fun _ => a),hf.map (fun _ => a)⟩

theorem sample_cost (hc : ∀ l, 0 < c l) (he : 0 ≤ ε) (old : LeafData E G tag Γ)
    (j : ∀ i, Q i → P i) (ext : Γ.Ext Δ j) (r : Entry β E) (k : Fin (batch G))
    {d : ℝ} (hd : 0 ≤ d)
    (h : Z.RealizesProfile (canonical Δ) (.full (tag r.leaf))
      (rise 0 (max 0 (r.height-d)) (bandOf c ε r)) (sample old Δ j r k)) :
    Δ.inc (raw (windowAt Z tag c ε (r,k)))
      (fun i w => readRaw Z (incl v) old.L (r,k) i (old.f i (j i w))) ≤
      Asymptotic.const Z.U ((tag r.leaf).mass * min r.height d *
        (Real.log (r.hi/r.lo) + 2*ε)) := by
  have ty := (letter old ext r.leaf).1
  have tt : Δ.Typed (tag r.leaf) (X := Z.R)
      (fun i w => readRaw Z (incl v) old.L (r,k) i (old.f i (j i w))) := by
    filter_upwards [ty] with i hh
    intro w z e
    exact congrArg (fun b : ↥(old.L r.leaf) =>
      Z.sec (branchOf (v := v) (incl v) r.aut (b.val k)) i) (hh e)
  have hz := h.has
  rw [Z.view_full] at hz
  rw [← price Z (tag r.leaf) (hc _) r.pos r.order he r.floor hd]
  refine upgrade tt ((realize tt).mp ?_)
  exact hz.congr (Eventually.of_forall fun i => funext fun w => (actual Z r.aut _ i).symm)

end
end Erdos366.RestoreGate
