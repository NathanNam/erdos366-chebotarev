import SK1186Plan
import SK1186Total
import SK1178End
import SK1140End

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


open Erdos366.Sim
open Matrix Finset Real Erdos366.Chain Erdos366.Noise Erdos366.Head WindowPrice
open scoped BigOperators
attribute [local instance] Test1162.fx Test1162.nx
set_option maxHeartbeats 9000000
set_option maxRecDepth 97000
variable {K : Type} [Field K] [NumberField K] {t : ℕ} {T : Fin t → Test1162 K}
  (C : Cascade1162 T) (v : InfinitePlace K) (φ : K →+* ℂ)

theorem get1186 {A : Type} {N : ℕ} (L : List A) (f : Fin N → A) (hL : L = List.ofFn f)
    (h : L.length = N) (j : Fin L.length) : L.get j = f (Fin.cast h j) := by
  subst L
  rw [List.get_eq_getElem,List.getElem_ofFn]
  rfl

def samples1186 (x : ∀ u, (T u).X) : ℕ → Fin C.m → ℂ :=
  backward1057 fun j : Fin C.n => fun i =>
    φ (arg1162 (T (C.page j)) (C.col j i) (x (C.page j)))

theorem margin1186 (j : Fin C.n) :
    charge746 (link1186 C v j) (fun x => samples1186 C φ x j.rev.val -
        backward1057 (fun k => C.μ k v) j.rev.val) =
    charge746 (C.link j v) (fun x i =>
      φ (arg1162 (T (C.page j)) (C.col j i) x) - C.μ j v i) := by
  simp only [samples1186,index1057,charge746,← expect1136,link1186]
  let g := fun (x : (T (C.page j)).X) (i : Fin C.m) =>
    φ (arg1162 (T (C.page j)) (C.col j i) x) - C.μ j v i
  have he := expect_pi_eval (X:=fun u => (T u).X) (C.page j)
    (fun x => (star (g x) ⬝ᵥ (C.link j v).G *ᵥ g x).re -
      (g x ⬝ᵥ (C.link j v).K *ᵥ g x).re)
  exact congrArg (fun y => (y + (C.link j v).G.trace.re)/2) he

theorem attach1186 (C₀ : ℝ) :
    ∃ W : Plan692 (Edge1074 (Fin C.m) C.n) (Fin C.m) C.n,
      W.bs = List.ofFn (link1186 C v) ∧
      W.e = Sum.inl ∧ W.p = masses1186 C C.n ∧ W.μ = backward1057 (fun k => C.μ k v) ∧
      W.l = freq1186 C 0 ∧
      (∀ j : Fin W.bs.length, (W.bs.get j).l = freq1186 C (j.val+1)) ∧
      (∀ i, (Real.exp (W.ρ (W.e i)) : ℂ) =
        (Real.exp C₀ : ℂ) * inlet (tail W.p) W.bs i i) ∧
      target1138 W.bs W.p (samples1186 C φ) W.μ (nodeKey W.bs W.e)
        (nodeKey_injective W.bs W.e W.labels) / 2 -
        (∑ i, ∑ j : Fin (W.bs.length+1), masses1186 C j.val i * track691 W.bs W.e W.ρ i j) +
        (∑ i, masses1186 C 0 i * (C₀ + (log (masses1186 C 0 i) -
          eulerMascheroniConstant)/2)) = nodeTotal1162 T C v φ := by
  obtain ⟨W,hw,he,hp,hm,hl,ho,hr,hx,hy⟩ := plan1186 C v C₀
  refine ⟨W,hw,he,hp,hm,hl,ho,hr,?_⟩
  have hpm : W.p = masses1186 C W.bs.length := by rw [W.len,hp]
  have hn (i) : 0 < masses1186 C W.bs.length i := by
    rw [W.len]
    exact div_pos C.sector.mass_pos (positive1186 C (Fin.last C.n) i)
  rw [hpm] at hx hy ⊢
  rw [exact1186 (masses1186 C) C₀ (samples1186 C φ) W.μ W.labels hn hx hy]
  unfold nodeTotal1162
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Fintype.sum_equiv (finCongr W.len) _ _ fun j => ?_
    let k := Fin.cast W.len j
    have hj : W.bs.get j = link1186 C v k := get1186 W.bs _ hw W.len j
    have hrev : j.rev.val = k.rev.val := by
      rw [Fin.val_rev,Fin.val_rev]
      exact congrArg (fun n => n - (j.val+1)) W.len
    have h₀ : masses1186 C j.val = fun i => C.sector.mass / C.edge k.castSucc i := by
      funext i
      exact congrArg (fun l => C.sector.mass / l i) (on1186 C k.castSucc)
    have h₁ : masses1186 C (j.val+1) = fun i => C.sector.mass / C.edge k.succ i := by
      funext i
      exact congrArg (fun l => C.sector.mass / l i) (on1186 C k.succ)
    rw [hj,hrev,hm,margin1186,h₀,h₁]
    rfl
  · rw [div_mul_eq_mul_div]
    have h₁ : masses1186 C W.bs.length = fun i => C.sector.mass / C.edge (Fin.last C.n) i := by
      rw [W.len]
      funext i
      exact congrArg (fun l => C.sector.mass / l i) (on1186 C (Fin.last C.n))
    rw [h₁]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.get1186
#print axioms Erdos366.Skeleton.Neutral.samples1186
#print axioms Erdos366.Skeleton.Neutral.margin1186
#print axioms Erdos366.Skeleton.Neutral.attach1186
