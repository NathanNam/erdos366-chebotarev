import CH77Order
namespace Erdos366.LoadGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
open scoped Classical
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.RegisterGate
variable {α : Type} {u : Ultrafilter α} {T : Series u} {P Q : α → Type}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]

def seedBill (L : List (Request T P)) :=
  (L.map (fun r => r.probe.seed.price)).sum

variable {W : α → Type} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]

/-- Construct one extension of the base. The tail equation records the
cost of any subsequent list evaluated in this very extension. -/
theorem build (L : List (Request T P)) (Γ : Ctx T W) (j : ∀ i, W i → P i) :
    ∃ (D : α → Type) (_ : ∀ i, Fintype (D i)) (_ : ∀ i, Nonempty (D i))
      (Ξ : Ctx T D) (g : ∀ i, D i → W i),
      Γ.Ext Ξ g ∧
      (∀ a ∈ L, Ξ.Supplies a.probe (fun i w => a.port i (j i (g i w)))) ∧
      Ξ.price - Γ.price - seedBill L = sequential L Γ j ∧
      ∀ R, sequential (L ++ R) Γ j =
        sequential L Γ j + sequential R Ξ (fun i => j i ∘ g i) := by
  induction L generalizing W with
  | nil =>
    refine ⟨W,inferInstance,inferInstance,Γ,fun _ => id,Γ.ext_refl,?_,?_,?_⟩
    · simp
    · simp [seedBill,sequential]
    · intro R
      simp [sequential]
  | cons a L ih =>
    let x := fun i => a.port i ∘ j i
    let V := fun i => W i × a.probe.Y i
    let _ : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
    let Δ := Γ.att a.probe x
    let k := fun i => j i ∘ (Prod.fst : V i → W i)
    obtain ⟨D,fd,nd,Ξ,g,ext,loaded,net,rest⟩ := ih (W := V) Δ k
    refine ⟨D,fd,nd,Ξ,fun i u => (g i u).1,(Γ.att_ext a.probe x).trans ext,?_,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact (Γ.supplies_att _ x).ext ext
      · exact loaded b h
    · change Ξ.price - Γ.price - (a.probe.seed.price + seedBill L) =
        Γ.inc a.probe x + sequential L Δ k
      rw [← net]
      change _ = Δ.price - Γ.price - a.probe.seed.price + _
      abel
    · intro R
      rw [List.cons_append,sequential,sequential]
      change Γ.inc a.probe x + sequential (L ++ R) Δ k = _
      rw [rest,← add_assoc]
      rfl

/-- The post-installation price is measured on the same free coordinates
used by build. All following tests read the original variables. -/
theorem adjoin (L : List (Request T P)) (Γ : Ctx T W) (j : ∀ i, W i → P i) :
    ∃ (D : α → Type) (_ : ∀ i, Fintype (D i)) (_ : ∀ i, Nonempty (D i))
      (Ξ : Ctx T D) (g : ∀ i, D i → W i),
      Γ.Ext Ξ g ∧
      (∀ a ∈ L, Ξ.Supplies a.probe (fun i w => a.port i (j i (g i w)))) ∧
      Ξ.price - Γ.price - seedBill L = sequential L Γ j ∧ Follow Γ j L Ξ g := by
  obtain ⟨D,fd,nd,Ξ,g,ext,loaded,net,rest⟩ := build L Γ j
  exact ⟨D,fd,nd,Ξ,g,ext,loaded,net,follow_of_tail Γ j L Ξ g rest⟩

end
end Erdos366.LoadGate
