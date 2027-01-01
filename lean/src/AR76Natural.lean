import AR76Depth

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {β δ : Type} {I B C J : Sector} {h r : ℝ}
    {t v : Tree β δ} {f : δ → ∀ i, G i →+ G i →+ G i} {x : β → W.Val G} {y z : W.Val G}

variable {D : α → Type} [∀ i, Finite (D i)] [∀ i, AddCommGroup (D i)]
    {g : δ → ∀ i, D i →+ D i →+ D i}

def send (W : World T) (ψ : ∀ i, G i →+ D i) (y : W.Val G) : W.Val D :=
  fun i w => ψ i (y i w)

theorem map_fragment (j : J ≤ I) (ψ : ∀ i, G i →+ D i) (hy : Fragment W I J y z) :
    Fragment W I J (send W ψ y) (send W ψ z) := by
  refine ⟨hy.1.map (fun i => ψ i),?_⟩
  intro a
  obtain ⟨c,hc⟩ := hy.2 a
  refine ⟨c,(hc.mask_map j ψ).congr (.of_forall fun i => ?_)⟩
  funext w
  exact map_sub (ψ i) (y i w) (z i w)

theorem map_run (ht : Ordered I t) (ψ : ∀ i, G i →+ D i)
    (hψ : ∀ m i a b, ψ i (f m i a b) = g m i (ψ i a) (ψ i b))
    (hy : Realizes W I f x t y) :
    Realizes W I g (fun n => send W ψ (x n)) t (send W ψ y) := by
  induction t generalizing y with
  | leaf B n =>
    change y = x n at hy
    subst y
    rfl
  | node J m l k il ik =>
    obtain ⟨a,b,ha,hb,u⟩ := hy
    refine ⟨_,_,il ht.2.2.1 ha,ik ht.2.2.2 hb,?_⟩
    have e : mix W (g m) (send W ψ a) (send W ψ b) = send W ψ (mix W (f m) a b) := by
      funext i w
      exact (hψ m i _ _).symm
    rw [e]
    exact map_fragment ht.1 ψ u

theorem natural (ht : Ordered I t) (ψ : ∀ i, G i →+ D i)
    (hψ : ∀ m i a b, ψ i (f m i a b) = g m i (ψ i a) (ψ i b))
    (hx : Available W (fun n => send W ψ (x n)) t)
    (hy : Realizes W I f x t y) {v : W.Val D}
    (hv : Realizes W I g (fun n => send W ψ (x n)) t v) (r : ℝ) :
    W.At (up r) (send W ψ y - v) :=
  independent ht hx (map_run ht ψ hψ hy) hv r

end
end Erdos366.QuotientTerm
