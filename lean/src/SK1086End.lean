import SK1085End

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


open Real Finset
variable {X : Type} (L : PriceModel) (z : X → L.K) (n : ℕ) (f : ℕ → ℝ)
set_option maxHeartbeats 970000

def cut1086 : Leg L X :=
  if h : f 0 = 0 then Leg.span L (fun k : Fin (n+1) => L.scl (f k.val) • z ^ k.val)
    (Submodule.subset_span ⟨0,by simp [h]⟩) else 0

theorem generate1086 (h : f 0 = 0) :
    (cut1086 L z n f).Gen (fun k : Fin (n+1) => L.scl (f k.val) • z ^ k.val) := by
  rw [cut1086,dite_eq_left h]
  exact Leg.gen_span ..

theorem zero1086 : cut1086 L z n 0 = finite991 L z n := by
  apply (generated991 L z n).unique _ |>.symm
  simpa only [Pi.zero_apply,PriceModel.scl_zero,one_smul] using generate1086 L z n 0 rfl

variable [Finite X]

theorem sandwich1086 (hz : ∀ x, L.av (z x) ≤ 1) (h : f 0 = 0) (hm : Monotone f) :
    cut1086 L z n f ≤ Leg.series L z f ∧
    Leg.series L z f ≤ cut1086 L z n f + Leg.power L (z^(n+1)) := by
  have hs := Leg.gen_series hz h hm
  have hc := generate1086 L z n f h
  have hp (x : X) : L.av ((z^(n+1)) x) ≤ 1 := by
    rw [Pi.pow_apply,map_pow]
    exact pow_le_one₀ (L.av.nonneg _) (hz x)
  refine ⟨hc.le fun i => hs.mem i.val,hs.le fun k => ?_⟩
  let i : Fin (n+1) := ⟨k%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hx := (hc.add (Leg.gen_power hp)).mem (i,k/(n+1))
  have hpow : i.val + (n+1)*(k/(n+1)) = k := Nat.mod_add_div k (n+1)
  simp only [smul_mul_assoc,← pow_mul,← pow_add,hpow] at hx
  exact L.shrink_scl (hm (show i.val ≤ k from Nat.mod_le _ _)) hx

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cut1086
#print axioms Erdos366.Skeleton.Neutral.generate1086
#print axioms Erdos366.Skeleton.Neutral.zero1086
#print axioms Erdos366.Skeleton.Neutral.sandwich1086
