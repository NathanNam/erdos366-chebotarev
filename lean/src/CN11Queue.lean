import CN11List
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

open Erdos366.BaseChange Erdos366.ReadingGate
open OAI.NumberTheory.Transcendence.Tensor
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {A B : α → Type} [∀ i, Finite (B i)] [∀ i, Nonempty (B i)]

theorem append_lower (q l : List (Request T A)) (Δ : Ctx T B) (j : ∀ i, B i → A i) :
    sequential q Δ j ≤ sequential (q ++ l) Δ j := by
  induction q generalizing B with
  | nil =>
    rw [List.nil_append,sequential]
    induction l generalizing B with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [sequential]
      exact add_nonneg (Δ.inc_nonneg _ _) (ih _ _)
  | cons a q ih =>
    rw [List.cons_append,sequential,sequential]
    exact add_le_add le_rfl (ih _ _)

omit [Fintype K] in
theorem queue_loaded {A : Z.ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {Λ : Ctx Z.series A} (new : K → LeafData E G tag Λ) (R₀ : K → List (Entry β E))
    (order : List K) (all : ∀ a, a ∈ order) (j : ∀ i, Q i → A i)
    (sup : ∀ b ∈ schedule Z new c ε R₀ R order,
      Δ.Supplies b.probe (fun i => b.port i ∘ j i)) :
    ∀ a, Loaded Z (incl v) (new a).L tag c ε (R₀ a ++ R) Δ (fun i => (new a).f i ∘ j i) := by
  intro a r hr n
  let x := (r,n)
  have hx : x ∈ expand (batch G) (R₀ a ++ R) :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨n,List.mem_finRange _,rfl⟩⟩
  let f := Erdos366.RegisterGate.ticket (I := fun z : Entry β E × Fin (batch G) => tag z.1.leaf)
    (windowAt Z tag c ε) (readRaw Z (incl v) (new a).L)
  have hf : f x ∈ requests Z (incl v) (new a).L tag c ε (R₀ a ++ R) :=
    List.mem_map.mpr ⟨x,hx,rfl⟩
  have hb : along (new a).f (f x) ∈ schedule Z new c ε R₀ R order :=
    List.mem_flatMap.mpr ⟨a,all a,List.mem_map.mpr ⟨f x,hf,rfl⟩⟩
  exact sup (along (new a).f (f x)) hb

end
end Erdos366.RestoreGate
