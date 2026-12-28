module
public import Bridge.ObsPrincipal
public import Bridge.PrincipalPieces

/-! Realization of the dimensionwise observation hypothesis. -/
public section
namespace AbsoluteHodge.Bridge.ObsGeom

theorem dimension_frames : DimensionFrames := @principal_frames_dim

end AbsoluteHodge.Bridge.ObsGeom
