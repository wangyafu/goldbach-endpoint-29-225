# B1 和线的 29/225 端点验证

目标是一个没有命题前提的 `endpoint_29_225`。结论须包含经典例外集、少表示和的精确幂次计数，以及同一阈值下的全二倍区间和下四分区间增长阶能量。保持现有 T12 源文件及原默认构建。以下记录的是锁定源码的检查和实施次序。

## 依赖与复核范围

- 已检查 `goldbach-frontier` 的锁定提交 `4824ce79dba1e714a50467412abaca049ce4b352`。本工程与该提交均使用 Lean `v4.33.1` 和 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。独立的原版 compact GRH 用不同的工具链，因此应使用该提交已回移的 `lean/vendor/grh-compact`。同一 Lean 环境即可加载两边声明。把上游构建产物隔离在工作目录，并用独立 B1 目标装配即可。 [锁定配置](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lakefile.toml)
- `Main` 由 `New.grh` 导出 `LFunction_ne_zero_of_half_lt_re` 和 `LFunction_eq_zero_re`。这两条可构造本地 `DirichletGRHInput`。上游报告记载两条的标准公理闭包。本地源码包及已搜索的工作目录没有相应预编译产物，公开发行没有二进制附件。已取得原发布版 release-lib 的 481 份源文件，逐文件匹配上游 SHA-256。当前 dry plan 显示 `Main` 需要 795 个上游模块，和 DS6 一起需要 3,527 个。已对这 3,527 个可见模块的导入闭包检查，未见 `PublishedKloostermanBoundWith`、`lichtmanDrappeau`、`pascadiTwoFrequency` 或 DS7 模块。该检查验证源码导入范围，最终声明还需 Lean 内核公理审计。上游指南为全量产物和日志预留约 10 GiB，本机约 4 GiB 可用，因此先构建已复用 Mathlib 缓存的窄入口，再分阶段编译实际 GRH。 [GRH 入口](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/vendor/grh-compact/src/Main.lean) · [上游验证记录](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/VERIFY.md)
- 锁定的四阶段 DS6 核由 `DS6.Finite.compact225` 给出。`compact225_certificate` 组合各次数的质量与终端峰值检查，`compact225_net_of_intervals` 扣掉原边界预算后给出严格有理正余量。记录的下界超过 $1/87000$，对应 9,996 个单形。GRH、原证书及公开 DS6 计数和能量入口的上游公理记录仍需以实际导入声明在本地复核。 [比较表](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6Data225Tables.lean) · [证书](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6Data225Certificate.lean)

## 已定位的精确端点缺口

1. **公开结论与数量级。** `goldbach_exceptional_double_sieve6` 要求 $\theta > 29/225$。`goldbach_energy_twenty_nine_225ths` 给固定 $k$ 的 $\varepsilon$ 界，目标为 `sumFailures` 的子集。仔细检查 `ds6_energy_of_certificate` 可见证明先选 $a>t$，再用正幂次吸收覆盖成本。公开定理的量词也允许阈值依赖 $k$ 和 $\varepsilon$，故不能给出 B1 同一阈值下的增长阶窗口。 [计数和能量签名](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6Compact225.lean) · [能量拼接](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6AnalyticEnergyJoin.lean)
2. **真实触界列与修补。** `compactGrid` 的 Type I 上限 $2032/3600=(1+t)/2$，双光滑短素数上限 $566/3600=1/8+t/4$。评分内部使用严格小于，允许域的闭包仍触界。例如 `compactD1` 的 `.typeI [0,4] (some 3)` 从三因子指数 $(500,1532-\varepsilon,1568+\varepsilon)/3600$ 趋近 Type I 墙。`compactD1` 的 `.full 0` 从短坐标 $566/3600$ 的左侧趋近；`.split 0 …` 使用同一短坐标墙。固定微截后，应把新旧截面之间的误差限制在墙带上，给改造后的核加入同符号约束相容的非负墙带罚项，复用 `boundaryMean_le`、`witness_mesh_exists` 的 $O(1/J)$ 思路，把新增总成本做至小于原证书正余量的一半。网格需保留两条旧墙并显式重映射因新墙细分的标签。原证书的余量已确定，改造后逐点符号及严格正余量尚待证明。 [评分定义](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6Defs.lean) · [墙带预算](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6GapModel.lean)
3. **初等谱估计的实际短板。** DS6 调用的是 `ds5_typeI2_grid` 与 `energy_typeI2_grid` 的初等路线，公开 DS6 的参数中没有 Kloosterman 谱命题。现有实现 `choose_record` 和能量版本使用 $64r\le a-t$ 且 $r>0$。因此单做微截后也要改参数选择，从列的固定内点余量支付展开参数和误差，并重新证明在实际自由项上的大谱平方积分。能量网格估计还把 $L^{10k}$ 用固定 $k$ 的幂次预算吸收，且谱是目标集的离散网格特化。B1 需要一般概率权的 $S'$、连续圆周积分、冻结前缀、小素数停止与长除子的 $X\log^{-C-6}X$ 一致估计。以 `l20_wideSet_to_narrowProbability` 和 `l11_l20_prefixSet_to_narrowProbability` 处理集合大谱与前缀，以 `typeI_squareIntegral_of_envelope` 处理已经取得点态包络的 Type I 部分。传递引理本身不会生成所需的上游端点集合估计。 [网格基本结果](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve5TypeI2Grid.lean) · [严格参数](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6PiecesGrid.lean) · [能量谱网格](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6AnalyticEnergyGrid.lean)
4. **物理和线。** `guarded_modelLowerBound`、`guarded_centeredGap`、`guarded_wholeInputs` 是可复用底座。它们用上游下四分区间的 `dsTargetSet`、离散网格和整侧因子。需要四个本地 `sumQuarter` 的实际少表示系数下界、统一步窗/低弧/包络以及 `wholeCircle` 的 $KX\log^2 X$。Droll 的奇异级数下界和锐主弧从 `GeneralTargets.singularTrunc_ge_one` 和 `modelMajorArcBoundSharp` 起步。核对 Ramanujan 和归一化，再构造二次矩及步窗包络的其余字段。当前已验证的三项桥接与余下包络见下节。 [物理差距](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6GapModel.lean) · [整侧模型](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6GapAssembly.lean) · [Droll 基本模型](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/GeneralModel.lean) · [锐主弧](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/ModelMajor.lean)

## 已实测的桥接

- 锁定上游源码在复用现有 Mathlib 缓存的窄构建中完成了 26 个模块，包括 `Statements`、`Goldbach.GeneralModel` 和 `Goldbach.ModelMajor`。本地完整 `Main` 尚未构建。已启动其 210 模块的 `New.Data.DataExist` 子闭包，设有磁盘余量保护。独立 `b1/lakefile.toml` 固定两个项目的 Lake 依赖，验证时用本地包覆盖复用已取回的精确源码与 Mathlib 缓存。
- `UpstreamModel` 已检查 Ramanujan 归一化、奇异级数下界、模型二次矩与锐主弧。模型权的对数平方界复用 `Goldbach.ModelCount.sum_inv_totient_divisors`、`sum_inv_multiples_le` 与 `selbergG_le`。主弧连接把负整数分子约化至非负模余数，并处理了空窗口。
- `ModelProfile` 已证明均匀的前缀 Fourier 估计经 Abel 分部求和可乘以原定义的 `profileBV`。`ModelPrefix` 与 `UnitModel` 已分别在连续窄 Farey 弧上验证 Ramanujan 模型与单位密度权的统一前缀估计。单位密度权复用 `Goldbach.sr_second_arc_of`、`Goldbach.PowerSavingRankRange.unit_expSum_le`、`Goldbach.sr_divisor_budget_of` 和 `Goldbach.ps_log_budget_of`。 [次级弧](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/SieveRangeLevelsAuxArc.lean) · [单位密度 Fourier 估计](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/PowerSavingRankRangeAuxUnit.lean)
- `upstream_drollModelInputs` 已编译并完成传递公理检查。第四个字段 `droll_step_center_envelope` 以两种模型的统一前缀界和 `modelFourier_mul_profile_bound` 构造。
- 用 Mathlib 的有理逼近和可测选择构造了实际的 `narrowFareyChart` 与 `wideFareyChart`。`upstreamWideArc_spec`、`upstreamWideArc_height` 验证实代表元上的上游弧条件与高度一致。`sumQuarter_closed_anchor` 验证四个本地目标区间各自落在同尺度的上游闭区间内，包含左端点。三处桥接都已通过定向构建与公理检查。
- `exists_uniform_wall_separation` 已通过编译。对任一固定网格，有限个未标记紧盒与其墙面具有共同的正间距。`DS6Cutoffs` 用这条引理构造同时作用于 Type I 与短素数两道墙的内移量，专门化正在构建。`typeI_strictEndpoint_square` 已验证，在 $2u<1+t$ 与 $s<\rho$ 下，从 Type I 点态包络得到统一的概率大谱平方积分幂次节省。其输入是归一化后的概率平方质量，量词无固定 $k$。后续须把实际截短、带前缀和筛因子的乘数项接到该包络。`fewSums_physical_le` 与 `exists_fewSums_centered_gap` 已验证，用真正素数对的计数吸收物理误差。后者在取得统一模型下界后，可给四个区间使用同一个少表示阈值。
- DS6 的首次 Lake 构建定位到锁定提交的 `VendorBridge` 配置遗漏。`GRHCharacterSum` 等模块列在 `roots`，但未被 `globs` 纳入。已在工作目录生成仅补充这些既有根模块的 Lake 配置覆盖，重试时继续使用锁定提交的原 Lean 源文件。

### 双光滑估计的阈值对齐

`DS5Plan.typeI2Grid` 的集合大小条件允许取 $a<t$，可以用短素数墙的内移量支付 $t-a$ 和正余量 $\sigma$，再选择足够小的前缀指数来满足 L20 的集合大小要求。`srUpper` 采用固定阈值 $\operatorname{srEta}(X)=(1+\log(2X))^{-5}$。`DS5Plan.typeI2Circle` 允许固定倍数 `level`，而本地 L20 和前缀传递需要随增长阶变化的阈值。可以直接用 `Goldbach.DS6.retained_square_of_charts`，其输入是任意可测区域的测度与倒高度二次矩界。用 `eventually_large_side_pointwise` 处理长侧，用 `probabilitySpectrum_measureReal_le` 和 `L15.integral_farey_envelope` 先给均匀集合权提供同一阈值下的测度与矩预算，随后走已证的 L20 与前缀传递。这样能沿用双光滑壳估计的连续入口，避开重做网格采样。普通 Type I 的相应步骤已编译为 `typeI_strictEndpoint_square`。 [连续双光滑壳估计](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6AnalyticEnergyShell.lean)

给定 `upstreamWideArc_spec`，可直接应用 `arcWide_centre` 为每个真实频率生成上游的 `wideCentres` 索引。将谱按这个可测索引拆成不相交集合，用 `upstreamWideArc_height` 标识每个积分中的高度。这样可以对归一化集合权支付连续输入的测度和倒高度预算。 [弧中心划分](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve5TypeI2ShellCharts.lean)

圆周到 $[0,1)$ 的积分转移、可测分片、任意阈值下的谱测度与倒高度二次矩、长侧积分估计均已通过 Lean 检查。两条可变阈值的转移引理已实际调用 L20 和 L11/L20，处理几何舍入及前缀带来的阈值折损。`DS6WideCharts` 和 `DS6Spectrum` 已写入上游弧中心与连续壳估计的接线，仍待真实依赖编译和传递公理检查。完整自由项还需要把实际筛后的盒、素数扭曲条件、Type I 前缀和统一片数预算组合起来。

`ds6_clipped_exponents` 已验证两道分析墙固定向内微截后，可同时取得严格低于 $29/225$ 的集合谱指数并留出阈值及前缀损失的余量。`exists_inverse_nat_below`、`scaled_cutoff_lt_iff`、`scaled_knot_count` 已验证可将截短量选成 $1/M$，在放大 $M$ 倍的网格内把截线移动一个整数单位，并保留原有结点的比较。

`guardedTensorMean_lower` 已通过 Lean，允许分解侧和整侧各变化一次，并将两次变化共同计入原墙带预算。`DS6ClippedScore`、`DS6ClippedMean` 与 `DS6WitnessClip` 已写出具体证书的构造，整侧仍按原残差取盒近似，分解侧才替换分析截线。正在等待真实上游依赖，以核验截短评分的统一绝对界、与原评分在未标记盒上的相等性及 `compact225_clipping` 保存完整正余量的结论。

整数网格的额外结点只拆分最低素数格。`count_refinedCellChoices` 与 `count_refinedCellListChoices` 已验证每个细化标签的原像重数，`sub_one_insertionSort` 已验证标签回映可以与 Type I 键的排序交换。`DS6ClippedTable` 用重数保留原表的所有系数，`compact225_clipped_tables` 将截短评分写成上游锐截分解可接收的合法表，并分别选取两侧的共同网格。这些实际表定理已进入依赖队列。随后用该表接入物理和线与截短版分解。

上游 `RangeParams.gap` 与 `RangeParams.stop_slack` 固定要求 $t<a$ 和 $4r\le a-t$，仍不能以端点谱的 $a<t$ 实参化。`RangeParams.primeSide` 的构造只用 $r$ 及其正性和上界。后续从该素数侧参数构造中心化模型，并单独从已截短的 Type I、双光滑列和本地 L16/L22 的停止预算证明端点自由项。上游 `WholeOK` 的低弧条件仍以固定大小的 `Targets` 和离散网格表述，转到本地概率谱时需另证连续条件。 [上游参数定义](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6RangeDefs.lean)

`sumQuarter_subset_zero_anchor` 已证明四个区间分别落入各自尺度的闭下四分区间。换尺度最多消耗一个固定对数幂，`l23_sum_energy_from_lower_quarter` 已使用原 `sum_energy_extend` 得到全区间的 $C+11k$ 和下四分区间的 $C+10k$。同一个少表示阈值用于四个区间。`exists_fewSums_fourierGap` 已处理左侧和右侧分解时的傅里叶转移。逐点比较始终按原有的两侧顺序相加。实际证书的转移已写入 `DS6CompactGap`，涵盖闭区间左端；端点的模型重叠用截线每步变化不超过 $1000/X$ 从已有开区间界恢复。

`Pieces.rampWeight_layers` 的切片数随尺度增加，系数恰好为 $1/X$。`mixedIntegral_sum_mul_le_of_uniform` 已验证绝对系数和控制平均后的混合积分。`l23_energy_of_mixed_bounds` 已复用原 `energy_of_comparison` 保留增长阶的 $10k$，后续可用同一界覆盖所有锐截层。实际切片接线已写入 `DS6CompactLayers`，仍需接入 L16/L22 后的锐截估计和上游初等谱估计。 [上游锐截平均](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6PiecesRamps.lean)

上游 `SieveRangeShell.full_grid_parseval` 与本地 `integral_sq_finite_fourier` 给出相同的系数平方和。`DS6WholeCircle` 已写出它们的等式桥接和全圆混合积分估计，构建排在实际系数差之后。继续检查上游 `WholeOK.low` 的实现，发现底层 `whole_low_full` 估计覆盖整个低弧网格，之后才限制到目标谱。低弧连续化因此可以直接从全低弧网格出发，需校验网格小区间与实际 Farey 高度的阈值、连续采样误差和步窗界。 [整侧方差和低弧](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6Variance.lean)

`New.Data.DataExist` 已通过独立 Lake 构建，随后已启动 `Main` 与 `GRHBridge` 的阶段构建。`ContinuousGrid` 已证明网格单元覆盖、有限 Fourier 和的采样误差以及平方积分的网格转移。`sampledWideFareyChart` 用上游 `chosenArc` 构造连续 Farey 图，`sampledFarey_low_square` 证明留出一单位高度即可把实际全低弧网格估计转为连续积分。`droll_step_grid_envelope` 在实际样点的所有高度上给出 Droll 模型差包络。上游便利引理 `window_mass_at` 将步窗误差放宽到 $X^{-1/8}$，已另证 `grid_stepWindow_mass_exact`，从同一方差估计保留精确的 $X^{-t}$。这些引理均已通过定向构建和公理检查，后续应用到 DS6 的实际整侧方差与系数。

`squareIntegral_stepWindow_of_expSum_variance` 已接通 `SieveRangeShell.full_grid_parseval`。长度为 1 的梳状方差提供系数二次矩，同一方差估计随后给出连续步窗的 $w+X^{-t}$ 界。`eventually_farey_lowSet_eq` 与 `squareIntegral_low_of_expSum_grid` 已将整侧低弧和连续自由谱对齐到同一个窄 Farey 图，低弧沿用阈值 $X^{1/120}$，上游全格低弧采用 $X^{1/60}$。实际分支的步窗、低弧和包络已分别写入 `DS6WholeStep`、`DS6WholeLow`、`DS6WholeEnvelope`，待依赖产物后验证。包络的连接使用 `Branch.center` 与 `DS5Plan.step` 的同一原子权重，差值留下有界变差剖面乘以两种 Droll 模型的差。

`pairedPrimeBranch_originalWeight` 已把一个带窗的短素数和两个有序粗因子的整数除数和写成 L16 的真实 `RoughPrimeBranch 3 2`。`LogBranchWindows` 已证明锐截和因子比例约束的对数仿射表示。`sum_pairedPrimeBranch_originalWeights` 已证明按全部有限比较结果求和的精确分解，包含原来的素数、平方自由和粗性条件。实际 `pairedColumn` 的矩形系数与 `undeletedPair` 的接线已写入 `DS6PairedColumns`，待上游验证。`CenteredSlot` 的分解侧每项有一个固定的 `RoughPrimeBranch`，实际 DS6 分解侧含不同因子数的单列和成对列，斜坡平均的锐截层数还随尺度增长。修补方案是在每个锐截层逐项建立 `CenteredSlot` 所需的 L15/L16/L22 预算，再用权重和控制全系列的混合积分。物理系数差及模型余量仍须在同一实际斜坡权重上验证。

冻结前缀的整数尺度 `prefixScale X m = (X - 1) / m + 1` 已经接通尺度约束 $X\le mY$ 和 $X^{1-r}\le Y\le X$。`eventually_prefixSpectrum_mass` 表明在 $a+2r<t$ 时，从本地端点的归一化概率平方质量可以支付 L11 的 $(4m/\eta)^2$ 整因子。`eventually_prefixSpectrum_height` 表明在 $r+\rho'<\rho$ 时可同时满足高度转移和分母上界。`eventually_prefixSpectrum_logBudget` 统一吸收了阈值减半和支撑长度换尺度两项开销。余下要同实际冻结列的前缀长度与削减后的短边条件对齐。

单列的素因子次序、有限窗口分解、L22 截断后的乘数系数、余因子的整数区间及绝对系数预算均通过了定向构建。`ordinary_typeI_continuous` 已在同一窄 Farey 图上调用上游次弧块估计。点态界对截断权和锐截区间统一，允许在取足够大的 $X$ 之后再选择斜坡层。`SingleFreeTypeI` 和 `SingleFreeSpectrum` 已按乘数与余因子重排 Fourier 和并调用 `typeI_strictEndpoint_square`，得到任意固定对数节省的连续平方积分界。真实 Type I 墙为冻结前缀预留的幂次余量由 `DS6SingleSpectrum` 接线，待实际表验证。

双列的 `pairedPrimeBranch_productFreePart` 已验证 L22 两侧截断容斥的精确展开，`pairedPrefix_product_le` 已验证两侧前缀乘积上界 $m\le X^{2r}$。`PairedFreeFourier` 与 `DS6PrefixBox` 保留原短素数坐标，在 $Y=\lceil X/m\rceil$ 处构造上游 `TwoSmoothBox`，在频率 $m\alpha$ 处恢复原相位。这使 L11 能作用于同一盒，而谱壳本身的参数独立于前缀指数。还需验证实际 `pairedColumn` 的冻结误差、盒的总绝对权重及全部锐截的统一谱预算。 [配对列的冻结参考](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6PiecesFreezing.lean) · [上游盒和权重](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve6PiecesFrozenFamily.lean)

`exists_endpoint29_parameters` 验证了选参所需的严格不等式。两条真实截线若各有正余量，可以同时给单列乘数、双列短素数、L11 的尺度与高度转移，以及双列盒总权重留出预算。`prefixScale_restore_saving` 接回尺度 $X$ 后保留幂次节省。`squareIntegral_sum_mul_le` 已验证按复系数绝对值之和的平方累计盒的积分。截短证书的点态符号和净余量仍由独立的 `DS6WitnessClip` 构建核验。

`DS6PairedFreezing` 已写出实际双列系数在所有墙带之外保持相等的连接，以及用墙带基数和除数预算控制全圆误差的证明。`DS6SharpBranches` 将单列与双列重新相加，使用比较核本身的 `sharpWeight`，并保留同一粗数阈值和平方自由条件。这两块与实际 `TwoSmoothBox` 的连续谱接线都已排入上游依赖后的验证队列。

实际 DS6 锐截含不同次数的分支。装配使用 `aggregateBranch_decomposition` 汇总停止矩形，并用 `CenteredSlice.toScaledPrimeSchur` 调用已验证的 L15 缩放估计。`eventually_aggregateProductError` 提供所有停止分支的统一 L22 预算。`eventually_energy_of_row_mixed` 用最小增长常数和统一对数预算汇总有限行，再调用现有能量演绎。这些汇总引理均已通过定向构建与公理审计。

`DS6SharpMixed` 在同一截短证书的锐截权上装配 L15、L16、L20、L22，并在斜坡平均后保留统一混合积分界。`DS6CompactEnergy` 使用该斜坡权的实际系数差和全圆界，导出闭下四分区间的增长阶能量。`B1_Endpoint29_225` 已写入无参数入口，调用锁定 `Main` 中的零点证明。这些实际模块仍在等待上游构建。入口的本地源文件导入闭包未达到 DS7、L05、L08 或 L09 模块。最终还需检查已编译声明的传递依赖。

截短网格的合法性和严格截线余量，以及所有未标记盒上的统一墙距，已用锁定上游原样的网格、墙与盒定义作独立 Lean 预检。中心片装配和单双列谱界合并已通过定向公理审计，正式 DS6 模块已接入这些引理。截短后对完整证书的净余量和偏差收费仍由 `DS6WitnessClip` 的实际构建验收。

## 实施及验收

1. 新增与 T12 原声明并存的 `SumEndpointModel`，重用 `l23_localEnergy`、`sum_energy_extend`、`local_count_of_energy`、`classicalExceptions_dyadic`，使证明端口和目标量词可独立验收。
2. 在同工具链下独立构建真实上游依赖，从窄模块开始。完成截短、墙带收费、四区间物理和线及严格内点下统一的大谱传递。由经过证明的构造生成同一个模型，再推出无参数 `endpoint_29_225`。
3. 对实际最终声明检查三项结论和量词，运行全量 `lake build`、源码扫描和 `#print axioms endpoint_29_225`。检查没有未证明的谱依赖，记录精确引用，并更新 `FORMALIZATION_STATUS.md`。
