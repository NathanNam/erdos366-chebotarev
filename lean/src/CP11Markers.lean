import CP11Tests
namespace Erdos366.ReturnGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open Erdos366.Literal Erdos366.Projection Erdos366.DualGate Erdos366.ReadingGate
open Erdos366.RegisterGate Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.LinearGate
open Erdos366.JointCost
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Transcendence.Arith
open Erdos366.MarkerGate Erdos366.ReplaceGate Erdos366.BatchGate Erdos366.RingGate
open Erdos366.MixedGate Erdos366.DigitMotion Erdos366.Columns
attribute [local instance] Erdos366.Columns.library_profiles
variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β]
    {G : ℕ} {tag : β → Sector} {v : FinPlace E} {κ : ℝ} {Z : ScaledModel v κ}
    {P Q : Z.ι → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q} {j : ∀ i, Q i → P i}
    {ε : ℝ} {c : β → ℝ}

/-- The letter projections need only be typed and at zero. -/
theorem one_packet (x : LeafData E G tag Γ) (hc : ∀ i, 0 < c i) (he : 0 ≤ ε)
    (e : Γ.Ext Δ j) (R : List (Entry β E)) :
    sequential (requests Z (incl v) x.L tag c ε R) Δ (fun i => x.f i ∘ j i) ≤
      Asymptotic.const Z.U (capacity (batch G) tag ε R) := by
  let _ : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite (Q i)
  let _ := x.fin
  let _ := x.ne
  let q := fun z : Entry β E × Fin (batch G) => scalarCost tag ε z.1
  have fee : ∀ z : Entry β E × Fin (batch G), (windowAt Z tag c ε z).defect (Probe.tap 0) =
      Asymptotic.const Z.U (q z) := fun z =>
    window_price Z (tag z.1.leaf) (hc z.1.leaf) z.1.pos z.1.order he z.1.floor
  have floor' : ∀ z : Entry β E × Fin (batch G), Held (X := Z.R) Δ (tag z.1.leaf) 0
      (fun i w => readRaw Z (incl v) x.L z i (x.f i (j i w))) := by
    intro z
    have hz := x.zero
    unfold AtZero at hz
    obtain ⟨ht,hb⟩ := (Erdos366.RawLetters.letters_iff (Γ := Δ)
      (A := fun l => ↥(x.L l)) (tag := tag) (f := fun i => x.f i ∘ j i)).mp
      ⟨x.loc.ext e, hz.ext e⟩ z.1.leaf
    let f := fun i (b : ↥(x.L z.1.leaf)) => Z.sec (Erdos366.Action.branchOf (v := v) (incl v) z.1.aut (b.val z.2)) i
    refine ⟨?_,hb.map f⟩
    filter_upwards [ht] with i h
    exact fun _ _ a => congrArg (f i) (h a)
  obtain ⟨_,_,_,_,_,_,_,_,_,up⟩ :=
    attach_priced (u := Z.U) (T := Z.series) (X := Z.R) (Q := Q) (ι := Entry β E × Fin (batch G))
      (P := fun _ => ∀ l, ↥(x.L l)) (I := fun z : Entry β E × Fin (batch G) => tag z.1.leaf)
      (windowAt Z tag c ε) (readRaw Z (incl v) x.L) q fee (expand (batch G) R)
      Δ (fun i => x.f i ∘ j i) floor'
  have eq' : ((expand (batch G) R).map q).sum = capacity (batch G) tag ε R :=
    sum_expand (batch G) tag ε R
  rw [eq'] at up
  exact up

/-- Arbitrary packet order and repetitions, including old markers. -/
theorem schedule_bound (x : K → LeafData E G tag Γ) (hc : ∀ i, 0 < c i) (he : 0 ≤ ε)
    (R₀ : K → List (Entry β E)) (R : List (Entry β E)) (order : List K) (e : Γ.Ext Δ j) :
    sequential (schedule Z x c ε R₀ R order) Δ j ≤
      Asymptotic.const Z.U (order.map fun a => capacity (batch G) tag ε (R₀ a ++ R)).sum := by
  induction order generalizing Q with
  | nil => simp [schedule,sequential]
  | cons a rest ih =>
    let t := (requests Z (incl v) (x a).L tag c ε (R₀ a ++ R)).map (along (x a).f)
    let r := (rest.map fun b => capacity (batch G) tag ε (R₀ b ++ R)).sum
    have h := prefix_le (schedule Z x c ε R₀ R rest) [] t Δ j (Asymptotic.const Z.U r)
      (fun Ω _ ex => by rw [sequential,zero_add]; exact ih (e.trans ex))
    rw [List.append_nil,show sequential t Δ j = _ from read_along _ _ Δ j] at h
    rw [List.map_cons,List.sum_cons,map_add]
    exact h.trans (add_le_add (one_packet (x a) hc he e _) le_rfl)


end
end Erdos366.ReturnGate
