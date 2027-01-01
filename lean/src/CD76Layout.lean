import CD76Packet
namespace Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {X Y ι β α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y} {p : Path A B}
    {I : Sector} {H S s h : ℝ} {t : Tree β Unit} {x : β → X → Vec ι}
    {v : Y → Vec ι} {r : Design} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P : α → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx T P} {f : ∀ i, P i → X}
    {R : Type} [Ring R]

omit [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] in
theorem original_supply (zero : AtZero Γ f) (x : β → X → Vec ι) (t : Tree β Unit) :
    Supplied Γ f x t := by
  unfold AtZero at zero
  induction t with
  | leaf J n => exact zero.map (fun _ => x n)
  | node _ _ _ _ il ir => exact ⟨il,ir⟩

/-- Actual finite shadows supply the two extension hypotheses. Their
alphabet, index set and integral coordinates can differ by packet. -/
theorem available_layout (basis : Vec ι ≃+ R)
    (a : Layout I S H (fun _ => Erdos366.QuotientTerm.coordinates basis) r x t p v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (locality : Γ.Local (fun _ => A) f) (zero : AtZero Γ f)
    (hs : 0 ≤ s) (height : h * 3^depth t ≤ 3*(s*H)) :
    Available Γ I (fun n i w => basis (x n (f i w))) t h (Set.range (basis ∘ v))
      (Erdos366.BaseChange.error u ι t (fun _ => s) H S) := by
  have sup := original_supply zero x t
  constructor
  · intro F _ _ φ
    exact supplied_inputs hx locality sup (reduced basis φ)
  intro Q fq nq Δ j ext
  let fq' : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite _
  obtain ⟨k,same,go⟩ := in_extension a ht hx hS hH locality sup ext
  obtain ⟨Ξ,c⟩ := go (fun _ => s) (.of_forall fun _ => hs)
  have mg := Erdos366.TapPrice.uniform same c.1 hS hH ht hx hs (supplied_ext sup ext)
  refine ⟨_,_,_,Ξ,fun i => (k i).run.back,fun i => basis ∘ v ∘ (k i).top,
    c.2.1,mg,?_,c.2.2.2.1.map (fun _ => basis),fun i w => ⟨(k i).top w,rfl⟩,?_⟩
  · filter_upwards [c.2.2.1] with i he
    intro a b e
    exact congrArg basis (he e)
  intro F _ _ φ a' ha hb
  have hh := (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 3^depth t)).trans height
  unfold AtZero at zero
  intro D _ _ Ω l e w sw
  exact match_shadow a same c.1 hS hH ht hx (zero.ext ext) hs ha hh (ring_rule basis φ) e w sw

end
end Erdos366.MixedGate
