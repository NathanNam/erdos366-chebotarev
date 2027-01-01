import BU78Finish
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

/-- Spectral, lines 2472–2474. The precision ultrafilter is
nonprincipal on a countable index set. No auxiliary scale is assumed. -/
theorem precision {α : Type} [Countable α] {u : Ultrafilter α}
    (free : ∀ i, u ≠ pure i) :
    ∃ d : α → ℝ, Tendsto d (u : Filter α) atTop := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat α
  have small : (u : Filter α) ≤ cofinite := u.le_cofinite_or_eq_pure.resolve_right
    (by rintro ⟨i,hi⟩; exact free i hi)
  have h : Tendsto f (u : Filter α) atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hf.tendsto_cofinite.mono_left small
  exact ⟨fun i => (f i : ℝ),tendsto_natCast_atTop_atTop.comp h⟩

variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I : Sector} {m : Unit → ∀ i, G i →+ G i →+ G i}
    {x y : β → W.Val G} {v z : W.Val G} {t : Tree β Unit}

/-- A realization can be transferred to new names for the leaves
that agree on a large set. A leaf at the root may change literally. -/
theorem change_inputs (h : ∀ n, ∀ᶠ i in u, x n i = y n i)
    (hz : Realizes W I m x t z) :
    ∃ z', Realizes W I m y t z' ∧ ∀ᶠ i in u, z i = z' i := by
  induction t generalizing z with
  | leaf J n =>
    change z = x n at hz
    subst z
    exact ⟨y n,rfl,h n⟩
  | node J op l r il ir =>
    obtain ⟨a,b,ha,hb,hz⟩ := hz
    obtain ⟨a',ra,ea⟩ := il ha
    obtain ⟨b',rb,eb⟩ := ir hb
    refine ⟨z,⟨a',b',ra,rb,hz.1,?_⟩,Eventually.of_forall fun _ => rfl⟩
    intro r
    obtain ⟨c,hc⟩ := hz.2 r
    refine ⟨c,hc.congr ?_⟩
    filter_upwards [ea,eb] with i ha hb
    funext w
    change m op i (a i w) (b i w) - z i w = m op i (a' i w) (b' i w) - z i w
    rw [ha,hb]

/-- Existence, approximation of every realization, and independence of
fragment choices at all real heights in the original precision world. -/
def Comparison (W : World T) (I : Sector) (m : Unit → ∀ i, G i →+ G i →+ G i)
    (x : β → W.Val G) (t : Tree β Unit) (v : W.Val G) (h : ℝ) :=
  (∃ z, Realizes W I m x t z) ∧
  (∀ z, Realizes W I m x t z → W.At (up h) (v-z)) ∧
  ∀ z z', Realizes W I m x t z → Realizes W I m x t z' →
    ∀ a : ℝ, W.At (up a) (z-z')

theorem compare_inputs [Countable α] (free : ∀ i, u ≠ pure i)
    {h H : ℝ} (eq : ∀ n, ∀ᶠ i in u, x n i = y n i)
    (cov : Covers W I m x H t v)
    (comp : ∀ z, Realizes W I m x t z → W.At (up h) (v-z)) :
    Comparison W I m y t v h := by
  have back : ∀ n, ∀ᶠ i in u, y n i = x n i :=
    fun n => (eq n).mono fun _ e => e.symm
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := cov.2.1 (precision free)
    obtain ⟨b,hb,_⟩ := change_inputs eq ha
    exact ⟨b,hb⟩
  · intro b hb
    obtain ⟨a,ha,ea⟩ := change_inputs back hb
    apply (comp a ha).congr
    filter_upwards [ea] with i e
    exact congrArg (fun j => v i - j) e.symm
  · intro b b' hb hb' r
    obtain ⟨a,ha,ea⟩ := change_inputs back hb
    obtain ⟨a',ha',ea'⟩ := change_inputs back hb'
    apply (cov.2.2 a a' ha ha' r).congr
    filter_upwards [ea,ea'] with i e e'
    exact congrArg₂ (fun j k => j - k) e.symm e'.symm

end
end Erdos366.ImageGate
