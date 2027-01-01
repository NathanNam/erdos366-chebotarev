import SK1474End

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 1650000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {T : Test1162 K}
    {κ Z : ℝ} {M : ℕ}

structure Family1475 (T : Test1162 K) where
  q : ℕ
  group : Fin q → Group1474 T
  separate : ∀ i j, i ≠ j → ∀ a b u v, (group i).col a u ≠ (group j).col b v
  r : Fin T.m → Option (InfinitePlace K → ℝ)
  unchanged : ∀ i a u, r ((group i).col a u) = none
  legal : ∀ i, match r i with
    | none => full1162 T i
    | some V => ∀ (v : InfinitePlace K) x,
        ‖v.embedding (arg1162 T i x)‖ ≤ Real.exp (V v)

variable (F : Family1475 T)
abbrev Id1475 := Σ i, Fin (F.group i).d
def sig1475 (j : Id1475 F) := signal1474 (F.group j.1) j.2
def used1475 : Set (Fin T.m) := {i | ∃ j : Id1475 F, i ∈ Set.range (sig1475 F j).col}

omit [IsGalois ℚ K] in
theorem slot1475 (i j : Id1475 F) {u : Fin (sig1475 F i).n}
    {v : Fin (sig1475 F j).n} (h : (sig1475 F i).col u = (sig1475 F j).col v) :
    i = j := by
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  have hij : i = j := by
    by_contra he
    exact F.separate i j he a b u v h
  subst j
  have he : (a,u) = (b,v) := (F.group i).inject h
  have ha := congrArg Prod.fst he
  exact congrArg (fun t => Sigma.mk i t) ha

omit [IsGalois ℚ K] in
theorem unchanged1475 (i : Fin T.m) (h : i ∈ used1475 F) : F.r i = none := by
  obtain ⟨⟨j,a⟩,u,rfl⟩ := h
  exact F.unchanged j a u

def blockSet1475 (Q : Modes1162 T InfinitePlace.embedding) : Set (Fin T.m) :=
  Set.range (fun z : Σ a, Fin (Q.block a).m => (Q.block z.1).col z.2)

variable (m : Fin F.q → ℕ) (z : Fin F.q → ℝ)
def bill1475 (κ : ℝ) := ∑ i, fee1474 (F.group i) κ (m i) (z i)

theorem assemble1475 (hk : 0 < κ) (hm : ∀ i, 0 < m i) (hz : ∀ i, 0 < z i) :
    ∃ Q : Modes1162 T InfinitePlace.embedding, Q.r = F.r ∧ blockSet1475 Q = used1475 F ∧
      (∑ i, ∑ v : InfinitePlace K, (Place.inf v).weight *
        price510 T (Q.block i) κ v v.embedding) ≤ bill1475 F m z κ := by
  choose A hi hr hp using fun j : Id1475 F =>
    averaged1473 (sig1475 F j) hk (hm j.1) (hz j.1)
  let e := (Fintype.equivFin (Id1475 F)).symm
  have hs (j : Id1475 F) (i : Fin (A j).m) :
      (A j).col i ∈ Set.range (sig1475 F j).col := by rw [← hr]; exact Set.mem_range_self i
  let Q : Modes1162 T InfinitePlace.embedding := {
    k := Fintype.card (Id1475 F)
    block := fun i => A (e i)
    r := F.r
    legal := F.legal
    disjoint := by
      rintro ⟨i,u⟩ ⟨j,v⟩ h
      obtain ⟨a,ha⟩ := hs (e i) u
      obtain ⟨b,hb⟩ := hs (e j) v
      have hij : i = j := e.injective (slot1475 F _ _ (ha.trans (h.trans hb.symm)))
      subst j
      have huv : u = v := hi (e i) h
      subst v
      rfl
    unchanged := fun i u => unchanged1475 F _ ⟨e i,hs _ u⟩ }
  refine ⟨Q,rfl,?_,?_⟩
  · ext a
    constructor
    · rintro ⟨⟨i,u⟩,rfl⟩
      exact ⟨e i,hs _ u⟩
    · rintro ⟨j,hj⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [← hr] at hj
      obtain ⟨u,hu⟩ := hj
      exact ⟨⟨i,u⟩,hu⟩
  · have he := e.sum_comp (fun j => ∑ v : InfinitePlace K, (Place.inf v).weight *
        price510 T (A j) κ v v.embedding)
    refine he.le.trans ((sum_le_sum fun j _ => hp j).trans ?_)
    rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => group1474 (F.group i) hk (m i) (z i)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Family1475
#print axioms Erdos366.Skeleton.Neutral.Id1475
#print axioms Erdos366.Skeleton.Neutral.sig1475
#print axioms Erdos366.Skeleton.Neutral.used1475
#print axioms Erdos366.Skeleton.Neutral.slot1475
#print axioms Erdos366.Skeleton.Neutral.unchanged1475
#print axioms Erdos366.Skeleton.Neutral.blockSet1475
#print axioms Erdos366.Skeleton.Neutral.bill1475
#print axioms Erdos366.Skeleton.Neutral.assemble1475
