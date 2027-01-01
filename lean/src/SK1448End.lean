import SK1447End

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


open SectorTap
open scoped NumberField
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
    {c : Cut} {d : ℝ}

variable {X J : Type} [Finite X] [Nonempty X] [Finite J] {A : Env X}
set_option maxHeartbeats 5900000


def residues1448 (L : Series u) (A : Env X) (c : Cut) (d : ℝ)
    (f : X → J → 𝓞 ℚ) (m : ι → ℕ) [∀ i, NeZero (m i)] :
    Read L (fun _ => A) :=
  (Probe.mask (I := c.I) (X := fun i => J → ZMod (m i)) c.J 0 (up d)).read
    (fun i x j => reduce1447 (m i) (f x j))

theorem transfer1448 (f : X → J → 𝓞 ℚ) (hf : A.Typed c.I f) :
    ∃ (N R : ℝ), ∀ ℓ : ℝ, 0 ≤ ℓ →
    ∃ s : Set (𝓞 ℚ), s.Finite ∧
      ∀ (d : ℝ), 0 ≤ d →
      ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u)
        (m p : ι → ℕ) [∀ i, NeZero (m i)] [∀ i, NeZero (p i)],
      (∀ᶠ i in u, Set.InjOn (reduce1447 (m i)) s) →
      (residues1448 L A c d f p).UB (residues1448 L A c d f m)
        (Asymptotic.const u (2 * fee N d (c.I.hi - c.I.lo) R ℓ)) := by
  let b := RingOfIntegers.basis ℚ
  let S := Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)
  obtain ⟨R,hR,hx⟩ := exists_bound b (fun z : X × J => f z.1 z.2)
  refine ⟨Nat.card (J × S),R,?_⟩
  intro ℓ hℓ
  let g (z : Box S (fun _ : J => R+ℓ+ℓ) × J) := z.1.val b z.2
  refine ⟨Set.range g,Set.finite_range _,?_⟩
  intro d hd ι u L m p _ _ hi
  obtain ⟨Y,_,_,B,e,π,k,hs⟩ := exists_cast (c:=c) (r:=fun _ : J => R)
    L b le_rfl hd hR hℓ hf (fun _ => hR) (fun _ => le_rfl) (fun x j => hx (x,j))
  refine k.ub_of_le fun W z hz => ?_
  have ht (r : ι → ℕ) (i : ι) : A.Typed c.I (fun x j => reduce1447 (r i) (f x j)) :=
    hf.post (fun y j => reduce1447 (r i) (y j))
  unfold residues1448
  rw [World.sees_read (.of_forall (ht p)), World.sees_read (.of_forall (ht m))]
  rintro ⟨ha,hm⟩
  refine ⟨ha,?_⟩
  rw [World.has_mask_pi c.le] at hm ⊢
  intro j
  obtain ⟨hT,hF⟩ := World.assigns_atom.mp (World.assigns_prod.mp hz.assigns).2
  let atJ (x : Box S (fun _ : J => R+ℓ+ℓ)) := x.val b j
  refine (decode1447 (hs W z hz j) (hT.map fun _ => atJ) (hF.map fun _ => atJ)
    (m:=m) ?_ (hm j)).send_exact (fun i => reduce1447 (p i))
  refine hi.mono fun i h => h.mono ?_
  rintro _ ⟨w,rfl⟩
  exact ⟨((z i w).2,j),rfl⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residues1448
#print axioms Erdos366.Skeleton.Neutral.transfer1448
