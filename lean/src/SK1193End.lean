import SK1192End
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


open Finset WindowPrice Profile ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx
set_option maxHeartbeats 9500000
set_option maxRecDepth 98000
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)

theorem cover1193 {Y : Type*} [SemilatticeSup Y] [OrderBot Y]
    (f : ∀ u, Fin (A u).m → Y) :
    (univ.sup fun u => univ.sup (f u)) =
    (univ.sup fun s : Ordinary1178 Q => f s.1.1 s.1.2) ⊔
      (univ.sup fun a => univ.sup fun k => univ.sup fun i =>
        f ((Q.c a).page k) ((Q.c a).col k i)) := by
  refine le_antisymm (Finset.sup_le fun u _ => Finset.sup_le fun m _ => ?_) ?_
  · let atCell := fun z : Σ a, Fin (Q.c a).n × Fin (Q.c a).m =>
      (⟨(Q.c z.1).page z.2.1, (Q.c z.1).col z.2.1 z.2.2⟩ : Σ u, Fin (A u).m)
    by_cases h : (⟨u,m⟩ : Σ u, Fin (A u).m) ∈ Set.range atCell
    · obtain ⟨⟨a,k,i⟩,he⟩ := h
      change (⟨(Q.c a).page k,(Q.c a).col k i⟩ : Σ u, Fin (A u).m) = ⟨u,m⟩ at he
      cases he
      refine le_sup_of_le_right (Finset.le_sup_of_le (mem_univ a) ?_)
      exact Finset.le_sup_of_le (mem_univ k) (Finset.le_sup_of_le (mem_univ i) le_rfl)
    exact le_sup_of_le_left
      (Finset.le_sup_of_le (mem_univ (⟨⟨u,m⟩,h⟩ : Ordinary1178 Q)) le_rfl)
  · have hs (u) (m : Fin (A u).m) :
        f u m ≤ (univ.sup fun j => univ.sup (f j)) :=
      Finset.le_sup_of_le (mem_univ u) (Finset.le_sup_of_le (mem_univ m) le_rfl)
    exact sup_le (Finset.sup_le fun s _ => hs s.1.1 s.1.2)
      (Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => hs _ _)

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {B : ∀ i, Env (X i)} (p : ∀ i, X i → ∀ u, (A u).X)
    (hp : ∀ᶠ j in L.U, (B j).Local (Env.pi (fun u => env1162 (A u))) (p j))

def entry1193 (S a : ℝ) (δ : ∀ u, Fin (A u).m → ℝ) (u : Fin n)
    (i : Fin (A u).m) : Read L.series B :=
  (((A u).w i).read L ((A u).band i) ((A u).h i - (a + ((A u).level : ℝ)*S))
    (((A u).w i).slope v κ + δ u i)).comap (fun j x => p j x u)

include hp in
theorem joint1193 (S a : ℝ) (δ : ∀ u, Fin (A u).m → ℝ)
    (hd : ∀ u i, Q.r u i = none → δ u i = 0) :
    (univ.sup fun u =>
      ((wins1181 (A u) (a + ((A u).level : ℝ)*S) L (δ u)).comap
        (fun j x => p j x u) : Read L.series B)) =
    (univ.sup fun s : Ordinary1178 Q => entry1193 L (B:=B) p S a δ s.1.1 s.1.2) ⊔
      (univ.sup fun i => request1192 L (Q.c i) (B:=B) p S a) := by
  refine Eq.trans ?_ ((cover1193 Q (entry1193 L (B:=B) p S a δ)).trans ?_)
  · refine Finset.sup_congr rfl fun u _ => ?_
    have hl : ∀ᶠ j in L.U, (B j).Local (env1162 (A u)) (fun x => p j x u) :=
      hp.mono fun _ h _ _ _ e => h e u
    exact Read.comap_finset_sup hl univ _
  · refine congrArg (_ ⊔ ·) (Finset.sup_congr rfl fun i _ => ?_)
    unfold request1192
    refine Finset.sup_congr rfl fun k _ => Finset.sup_congr rfl fun m _ => ?_
    rw [entry1193,hd _ _ (Q.unchanged i k m),add_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cover1193
#print axioms Erdos366.Skeleton.Neutral.entry1193
#print axioms Erdos366.Skeleton.Neutral.joint1193
