import SK811End
import SK743End
import SK741End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Matrix Finset Real Erdos366.Chain Erdos366.Noise Sensor WindowPrice PowerPrice
variable {D X J K : Type} [Fintype D] [DecidableEq D] [Field K]
    {A : Env X} {N : ℕ} (P : Mux K A J D N) (α : ℝ)
    (v : InfinitePlace K) [Fintype X] [Fintype J]
local notation "I₀" => D ⊕ (Fin N × D)
set_option maxHeartbeats 3900000
set_option maxRecDepth 25000

theorem assemble812 (μ : ℕ → D → ℂ)
    (hi : Function.Injective (fun i : D => (P.base i).lo))
    (ho : ∀ j : Fin N, ∀ i k, (P.base i).lo ≤ (P.base k).lo →
       (bandAt (P.base i) j.succ.val).lo ≤ (bandAt (P.base k) j.succ.val).lo)
    (b : Fin N → Link I₀ D)
    (he : ∀ j i, (b j).e i = Sum.inr (j,i))
    (hl : ∀ j i, (b j).l i = (bandAt (P.base i) j.succ.val).lo)
    (hL : ∀ j i, 0 < ((b j).L i i).re ∧ (((b j).L i i).re : ℂ) = (b j).L i i)
    (hU : ∀ j i, 0 < ((b j).U i i).re ∧ (((b j).U i i).re : ℂ) = (b j).U i i)
    (hlow : ∀ j t i, (b j).L t i ≠ 0 → (P.base i).lo ≤ (P.base t).lo) :
    ∃ W : Plan692 I₀ D N,
      normalized692 P W α ∧ W.l = (fun i => (P.base i).lo) ∧
      (∀ (j : Fin W.bs.length) i, (W.bs.get j).l i = (bandAt (P.base i) j.succ.val).lo) ∧
      mean692 P W v / 2 - debit691 (site692 P W) (track691 W.bs W.e W.ρ) +
      (∑ i, P.weight i * lossRate α) =
      (∑ i, endMass753 P i) * (1-eulerMascheroniConstant)/2 +
      (∑ i, P.weight i)*exp (-2*α)/2 + ∑ j, entry811 P v.embedding μ b j := by
  have hp (i) : 0 < endMass753 P i :=
    mul_pos (P.weight_pos i) (pow_pos (ratio_pos _) _)
  have labels := labels741 b he
  have lower : ∀ a ∈ List.ofFn b, ∀ t i, a.L t i ≠ 0 → (P.base i).lo ≤ (P.base t).lo := by
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact hlow j
  have ordered : ∀ a ∈ List.ofFn b, ∀ i k, (P.base i).lo ≤ (P.base k).lo → a.l i ≤ a.l k := by
    intro a ha i k h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    rw [hl,hl]
    exact ho j i k h
  obtain ⟨W,hW,hbs,he',hw,hp',hm,hx,hy⟩ :=
    plan743 P α hp μ List.length_ofFn labels hi lower ordered
      (fun a ha i => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha;exact hL j i)
      (fun a ha i => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha;exact hU j i)
  have hget (j : Fin W.bs.length) : W.bs.get j = b (Fin.cast W.len j) := by
    rw [List.get_eq_getElem]
    have h : ∀ (l : List (Link I₀ D)) (_ : l = List.ofFn b)
        (k : ℕ) (hk : k < l.length) (hn : k < N), l[k] = b ⟨k,hn⟩ := by
      intro l h k hk hn
      subst l
      rw [List.getElem_ofFn]
    exact h _ hbs _ j.isLt (lt_of_lt_of_eq j.isLt W.len)
  refine ⟨W,hW,hw,?_,?_⟩
  · intro j i
    simp only [hget,hl,Fin.val_succ,Fin.val_cast]
  rw [mean692,hp',hm]
  apply bill811 P α v.embedding μ b W.labels W.len hget
  · rw [hbs,he']
    exact hx
  rw [hbs]
  exact hy

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.assemble812
