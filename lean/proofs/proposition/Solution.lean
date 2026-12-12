-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.FiniteGroups.Partitions.MuhieOteraRussoExistence

open D5.S3.FiniteGroups.MuhieOteraRussoBreadth

private theorem muhieOteraRussoNoPartition {G : Type} [Group G]
    (h : ¬ Nonempty (NontrivialSubgroupPartition G)) :
    ¬ muhieOteraRussoHasNontrivialPartition G := by
  rintro ⟨P, hNontrivial, hDistinct, hUnique⟩
  exact h ⟨{
    members := P
    member_ne_bot := hNontrivial
    exists_distinct := hDistinct
    unique_member := hUnique
  }⟩

private theorem muhieOteraRussoGlobalBreadth_eq (G : Type) [Group G] [Finite G] :
    muhieOteraRussoGlobalBreadth G = globalBreadth G := by
  unfold muhieOteraRussoGlobalBreadth globalBreadth <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  have h :=
    D5.S3.FiniteGroups.MuhieOteraRussoExistence.exists_simple_and_nonsimple_nonpartitioned
  unfold wishpool_target_prop
  constructor
  · obtain ⟨G, groupG, finiteG, hSimple, hPartition, hBreadth⟩ := h.1
    refine ⟨G, groupG, finiteG, hSimple, @muhieOteraRussoNoPartition G groupG hPartition, ?_⟩
    rw [@muhieOteraRussoGlobalBreadth_eq G groupG finiteG]
    exact hBreadth
  · obtain ⟨G, groupG, finiteG, hNonsimple, hPartition, hBreadth⟩ := h.2
    refine ⟨G, groupG, finiteG, hNonsimple, @muhieOteraRussoNoPartition G groupG hPartition, ?_⟩
    rw [@muhieOteraRussoGlobalBreadth_eq G groupG finiteG]
    exact hBreadth
