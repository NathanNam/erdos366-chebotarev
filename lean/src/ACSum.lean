import ACRules

/-! Insert a constant coordinate or sum out a leg using a single-site matrix.
Iterate over the finite support of an arbitrary layout. -/
namespace Erdos366.Prices
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {K X Y : Type} [Field K] {W : Finset Plane → ℝ} {v : AbsoluteValue K ℝ}
namespace Functional
variable (P : Functional W v)

theorem insert_leg {I : Type} [Finite I] [Nonempty I] [Finite Y] [Nonempty Y]
    (a : Plane) (M : Layout Plane Y) (U : Y → K) :
    P.val ((Layout.atom a I).prod M) (fun z => U z.2) ≤ P.val M U := by
  refine le_trans ?_ (P.unit_prod M U a).le
  exact P.point a M (fun _ _ => 1) (by simp) _ _ (by simp)

theorem sum_leg {I : Type} [Fintype I] [Nonempty I] [Finite Y] [Nonempty Y]
    (a : Plane) (M : Layout Plane Y) (T : I × Y → K) :
    P.val M (fun y => ∑ i, T (i,y)) ≤ P.val ((Layout.atom a I).prod M) T := by
  refine le_trans (P.unit_prod M (fun y => ∑ i, T (i,y)) a).ge ?_
  exact P.point a M (fun _ _ => 1) (by simp) _ _ (by simp)

theorem add_drop [Fintype X] [Nonempty X] [Finite Y] [Nonempty Y]
    (L : Layout Plane X) (M : Layout Plane Y) (s : Finset Plane) (hc : L.supp ⊆ s) :
    (∀ U : Y → K, P.val (L.prod M) (fun z => U z.2) ≤ P.val M U) ∧
    (∀ T : X × Y → K, P.val M (fun y => ∑ i, T (i,y)) ≤ P.val (L.prod M) T) := by
  induction s using Finset.induction_on generalizing X with
  | empty =>
    have : Subsingleton X :=
      ⟨fun x y => L.separate fun a => L.rel_of_notMem (fun h => by simpa using hc h) x y⟩
    let x₀ := Classical.arbitrary X
    let e : X × Y ≃ Y := ⟨Prod.snd, fun y => (x₀,y),
      fun z => Prod.ext (Subsingleton.elim ..) rfl, fun _ => rfl⟩
    have he : L.prod M = M.comap e := by
      ext a x y
      exact ⟨fun h => h.2, fun h =>
        ⟨by rw [Subsingleton.elim x.1 y.1], h⟩⟩
    constructor
    · intro U
      exact (P.reindex _ _ e he _ U (fun _ => rfl)).le
    · intro T
      refine (P.reindex _ _ e he T _ ?_).ge
      intro z
      exact (Finset.sum_eq_single_of_mem (f := fun i => T (i, e z)) z.1 (Finset.mem_univ _)
        (fun i _ hi => (hi (Subsingleton.elim ..)).elim)).symm
  | @insert a s _ ih =>
    obtain ⟨I,Z,hI,hZ,hne,R,e,_,ha,hl⟩ := L.exists_split a
    have : Nonempty Z := ⟨(e (Classical.arbitrary X)).2⟩
    let := Fintype.ofFinite I
    let := Fintype.ofFinite Z
    have hR : R.supp ⊆ s := by
      rintro b hb
      have hb' : b ∈ L.supp := by
        rw [hl,Layout.supp_comap]
        obtain ⟨x,y,h⟩ := hb
        let i := Classical.arbitrary I
        exact ⟨(i,x),(i,y),fun H => h H.2⟩
      exact (Finset.mem_insert.mp (hc hb')).resolve_left (fun h => ha (h ▸ hb))
    obtain ⟨up,down⟩ := ih R hR
    let E := (e.prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc I Z Y)
    have he : L.prod M = ((Layout.atom a I).prod (R.prod M)).comap E := by
      rw [hl]
      ext b x y
      exact and_assoc
    constructor
    · intro U
      refine le_trans ?_ (up U)
      refine le_trans ?_ (P.insert_leg (I:=I) a (R.prod M) (fun z => U z.2))
      exact (P.reindex _ _ E he (fun z => U z.2) (fun z => U z.2.2) (fun _ => rfl)).le
    · intro T
      let V : I × Z × Y → K := fun x => T (e.symm (x.1,x.2.1),x.2.2)
      have hv : P.val (L.prod M) T = P.val ((Layout.atom a I).prod (R.prod M)) V := by
        refine P.reindex _ _ E he T V ?_
        rintro ⟨x,y⟩
        change T (x,y) = T (e.symm (e x),y)
        rw [e.symm_apply_apply]
      have hs : (fun y => ∑ i, T (i,y)) = fun y => ∑ z, ∑ i, V (i,z,y) := by
        funext y
        rw [Finset.sum_comm (f := fun z i => V (i,z,y)), ← Fintype.sum_prod_type'
            (fun i z => V (i,z,y))]
        exact (Equiv.sum_comp e.symm (fun x => T (x,y))).symm
      rw [hv,hs]
      exact (down (fun z => ∑ i, V (i,z))).trans (P.sum_leg a (R.prod M) V)

end Functional

end
end Erdos366.Prices
