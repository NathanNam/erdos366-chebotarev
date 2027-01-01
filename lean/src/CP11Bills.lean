import CP11Markers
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
variable [Fintype K] {S : Type} [Ring S] {t : Tree β Unit}

/-- All outputs of one tuple, including every ordinate of the system. -/
def outputs {α : Type} {Q : α → Type} {K S : Type} (y : K → ∀ i, Q i → S) : Set (K → S) :=
  Set.range (fun b : Σ i, Q i => fun a => y a b.1 b.2)

omit [Fintype β] in
/-- One finite range for a joint reading. The packets may be dependent. -/
theorem joint_shadow {y : K → ∀ i, Q i → S} {I : Sector} {h : ℝ}
    (hy : ∀ a, ∃ x, Shadow Δ I x t h (y a)) :
    Δ.Typed (rootSector t) (X := fun _ => K → S) (fun i w a => y a i w) ∧
    Δ.At (X := fun _ => K → S) 0 (fun i w a => y a i w) ∧ (outputs y).Finite := by
  choose x B hB hy using hy
  constructor
  · have H := eventually_all.mpr (fun a => (hy a).1)
    filter_upwards [H] with i hi
    exact fun _ _ eq => funext fun a => hi a eq
  constructor
  · exact (Ctx.at_pi (X := fun (_ : K) _ => S)).mpr (fun a => (hy a).2.1)
  · let _ : ∀ a, Finite ↥(B a) := fun a => (hB a).to_subtype
    apply (Set.finite_range (fun v : ∀ a, ↥(B a) => fun a => (v a).val)).subset
    rintro _ ⟨⟨i,w⟩,rfl⟩
    exact ⟨fun a => ⟨y a i w,(hy a).2.2.1 i w⟩,rfl⟩

/-- A real cost with an explicit upper bound, without an endpoint
representation hypothesis or a cardinality factor for the tests. -/
theorem real_bill (old : K → LeafData E G tag Γ) (e : Γ.Ext Δ j)
    (hc : ∀ i, 0 < c i) (he : 0 ≤ ε) (R₀ : K → List (Entry β E)) (R : List (Entry β E))
    (order : List K) {y : K → ∀ i, Q i → S} {I : Sector} {h : ℝ}
    (hy : ∀ a, ∃ x, Shadow Δ I x t h (y a))
    {Λ : Type} {A : Λ → Type} [∀ l, AddCommGroup (A l)]
    (g : ∀ l, (K → S) →+ A l) (ok : ∀ l, Admits (A l))
    (d : Λ → ℝ) (hd : ∀ l, d l ≤ testTop G) (l : List Λ) :
    let a := (schedule Z old c ε R₀ R order).map (along j)
    let bill := billOf Z.series (A := fun w _ => A w) (fun w _ => g w) d
      (l.map Sum.inr ++ a.map Sum.inl) Δ (fun _ => id) (fun i w a => y a i w)
    bill = Asymptotic.const Z.U (Asymptotic.st bill) ∧ 0 ≤ Asymptotic.st bill ∧
    Asymptotic.st bill ≤ (rootSector t).width (fun _ => testTop G) * Real.log (outputs y).ncard +
      (order.map fun k => capacity (batch G) tag ε (R₀ k ++ R)).sum := by
  intro a bill
  obtain ⟨ty,zero,fin⟩ := joint_shadow hy
  have h := whole_tests (rootSector t) Δ (fun i w a => y a i w) ty zero fin
    (fun i w => ⟨⟨i,w⟩,rfl⟩) g ok d (test_nonneg G) hd l a
    (order.map fun k => capacity (batch G) tag ε (R₀ k ++ R)).sum (by
      intro D _ _ Ω k ext
      unfold a
      rw [read_along]
      exact schedule_bound old hc he R₀ R order (e.trans ext))
  have rep := Asymptotic.const_st_of_nonneg h.1 h.2
  exact ⟨rep.symm,Asymptotic.const_nonneg.mp (h.1.trans_eq rep.symm),
    Asymptotic.const_le.mp (rep.le.trans h.2)⟩


end
end Erdos366.ReturnGate
