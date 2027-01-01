import SK1185End
import SK1074End
import SK741End
import SK921End
import SK743End
import SK1057End
import SK1178End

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


open Matrix Erdos366.Chain Erdos366.Noise WindowPrice
open scoped BigOperators
set_option maxHeartbeats 7000000
set_option maxRecDepth 80000
variable {K : Type} [Field K] [NumberField K] {t : ℕ} {T : Fin t → Test1162 K}
  (C : Cascade1162 T) (v : InfinitePlace K)
local notation "D₀" => Fin (Cascade1162.m C)
local notation "H₀" => Edge1074 (Fin (Cascade1162.m C)) (Cascade1162.n C)

def link1186 (j : Fin C.n) : Link H₀ D₀ :=
  let b := C.link j v
  ⟨fun i => .inr (j,i), b.l,b.U,b.L,b.G,b.K,b.gp,b.ks,b.pd,b.gu,b.gl,b.hi,b.hu⟩

def freq1186 (j : ℕ) : D₀ → ℝ :=
  if h : j < C.n+1 then C.edge ⟨j,h⟩ else C.edge (Fin.last C.n)

theorem on1186 (j : Fin (C.n+1)) : freq1186 C j.val = C.edge j := by
  simp only [freq1186,dite_eq_left j.isLt]

theorem positive1186 (j : Fin (C.n+1)) (i : D₀) : 0 < freq1186 C j.val i := by
  rw [on1186]
  have hO : StrictMono fun k => C.edge k i := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro k
    obtain ⟨_,_,hl,hu⟩ := C.legs k i
    rw [← hl,← hu]
    exact ((T (C.page k)).band (C.col k i)).lt
  let z := (⟨0,C.hn⟩ : Fin C.n)
  refine lt_of_lt_of_le ?_ (hO.monotone (Fin.zero_le j))
  exact lt_of_lt_of_eq ((T (C.page z)).band (C.col z i)).pos (C.legs z i).2.2.1

def masses1186 (j : ℕ) (i : D₀) := C.sector.mass / freq1186 C j i

theorem plan1186 (C₀ : ℝ) :
    ∃ W : Plan692 H₀ D₀ C.n, W.bs = List.ofFn (link1186 C v) ∧
      W.e = Sum.inl ∧ W.p = masses1186 C C.n ∧ W.μ = backward1057 (fun k => C.μ k v) ∧
      W.l = freq1186 C 0 ∧
      (∀ j : Fin W.bs.length, (W.bs.get j).l = freq1186 C (j.val+1)) ∧
      (∀ i, (Real.exp (W.ρ (W.e i)) : ℂ) =
        (Real.exp C₀ : ℂ) * inlet (tail W.p) W.bs i i) ∧
      (∀ i, W.ρ (W.e i) = C₀ + Real.log (inlet (tail W.p) W.bs i i).re) ∧
      (∀ (j : Fin W.bs.length) i, W.ρ ((W.bs.get j).e i) =
        Real.log ((W.bs.get j).U i i).re +
        Real.log (inlet (tail W.p) (W.bs.drop (j.val+1)) i i).re) := by
  let l := freq1186 C
  let p := masses1186 C C.n
  let bs := List.ofFn (link1186 C v)
  have len : bs.length = C.n := List.length_ofFn
  have hget (j : Fin bs.length) : bs.get j = link1186 C v (Fin.cast len j) := by
    unfold bs
    rw [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  have hlabels : Function.Bijective (Erdos366.Affine.label bs Sum.inl) :=
    labels741 (link1186 C v) (fun _ _ => rfl)
  have hpos (i) : 0 < p i :=
    div_pos C.sector.mass_pos (positive1186 C (Fin.last C.n) i)
  have ht := tail743 (l:=l bs.length) hpos
  have hl (j : Fin bs.length) (s i) : (bs.get j).L s i ≠ 0 → l j.val i ≤ l j.val s := by
    change _ → freq1186 C (Fin.cast len j).castSucc.val i ≤ freq1186 C (Fin.cast len j).castSucc.val s
    rw [on1186,hget]
    exact C.lower (Fin.cast len j) v s i
  have ho (j : Fin bs.length) : (bs.get j).l = l (j.val+1) := by
    change _ = freq1186 C (Fin.cast len j).succ.val
    rw [on1186,hget]
    exact C.outgoing (Fin.cast len j) v
  have hreal (z : ℂ) (h : z.im = 0) : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [h]
  have hdiag (b : Link H₀ D₀) (hb : b ∈ bs) (i) :
      (0 < (b.L i i).re ∧ ((b.L i i).re : ℂ) = b.L i i) ∧
      (0 < (b.U i i).re ∧ ((b.U i i).re : ℂ) = b.U i i) := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
    rw [hget]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := C.diag (Fin.cast len j) v i
    exact ⟨⟨h₁,hreal _ h₂⟩,h₃,hreal _ h₄⟩
  obtain ⟨ρ,hA,hB,hC,hD,hE⟩ := radius921 l (fun _ => C₀) hlabels ht.1 ht.2.1 hl
    (fun j i => congrFun (ho j) i) ht.2.2 (fun b hb i => (hdiag b hb i).1)
    (fun b hb i => (hdiag b hb i).2)
  have hi : Function.Injective (l 0) := by
    change Function.Injective (freq1186 C (0 : Fin (C.n+1)).val)
    rw [on1186]
    exact C.distinct 0
  let W : Plan692 H₀ D₀ C.n := ⟨bs,len,Sum.inl,hlabels,ρ,p,
    backward1057 (fun k => C.μ k v),l 0,fun i => (hpos i).le,hA,hi,hB⟩
  exact ⟨W,rfl,rfl,rfl,rfl,rfl,ho,hC,hD,hE⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.link1186
#print axioms Erdos366.Skeleton.Neutral.freq1186
#print axioms Erdos366.Skeleton.Neutral.on1186
#print axioms Erdos366.Skeleton.Neutral.positive1186
#print axioms Erdos366.Skeleton.Neutral.masses1186
#print axioms Erdos366.Skeleton.Neutral.plan1186
