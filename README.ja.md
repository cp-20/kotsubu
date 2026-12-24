# Kotsubu (小粒)

[English](README.md) · [APIリファレンス](docs/api.md) · [ベンチマーク](https://cp-20.github.io/kotsubu/) · [ビルド手順](CONTRIBUTING.md)

Kotsubuは、Cloudflare WorkersとNode.jsで画像を縮小・変換するライブラリです。アニメーションGIFを、動きを保ったままWebPに変換できます。コーデックは同梱のWebAssemblyで動きます。外部の画像変換サービスや、実行時に必要なnpm依存パッケージはありません。

```sh
npm install kotsubu
```

オフラインで使う場合は、[GitHub Releases](https://github.com/cp-20/kotsubu/releases/latest)からビルド済みの `.tgz` をダウンロードし、`npm install` にファイルのパスを指定してください。

```js
import { readFile, writeFile } from "node:fs/promises";
import { convert } from "kotsubu/lite";

const image = await convert(await readFile("input.gif"), {
  width: 128,
  height: 128,
  quality: 90,
});
await writeFile("thumbnail.webp", image.data);
console.log(image.width, image.height, image.frames);
```

この例では縦横比を保ち、128px四方に収まるように縮小します。小さいラスター画像は拡大しません。既定の出力はQ90のWebPです。`quality: 100` を指定すると、**縮小後の画素**をWebPで可逆圧縮します。縮小で失われた細部は戻りません。

`kotsubu/lite` と `kotsubu` は同じ関数を提供します。AVIFやHEICも扱う場合は `kotsubu` を選んでください。入力は `Uint8Array`、`ArrayBuffer`、Node.jsの `Buffer`、バイト列の `ReadableStream` に対応します。上限はどちらも**8MiB**です。

## 目的に合う関数を選ぶ

| 目的 | 関数 | 結果 |
| --- | --- | --- |
| 形式や寸法の上限を指定する | `convert(input, options)` | 元より大きくなっても指定形式に変換。変換できない場合はエラー |
| 転送量を抑える | `optimize(input, options)` | 元の画像を含む候補から最小のものを選択。同じサイズなら原本を優先 |
| 変換前後の寸法を調べる | `metadata(input, bounds)` | 寸法とフレーム数。形式によっては実際の変換と同程度の処理が必要 |

```js
import { readFile } from "node:fs/promises";
import { optimize } from "kotsubu";

const bytes = await readFile("input.png");
const result = await optimize(bytes, { width: 256, quality: 95 });
console.log(result.action, result.contentType, result.data.byteLength);
```

画像も変換する場合は、`convert` の戻り値から `width`、`height`、`frames` を取得できます。先に `metadata` を呼ぶと、同じ変換を2回行うことがあります。

`optimize` では、原本や軽量化したSVGが選ばれると、指定した寸法を超えたり、元の形式やメタデータが残ったりします。配信時は `result.action` と `result.contentType` を確認してください。信頼できない画像を受け取る場合は `convert` でラスター画像に変換することを推奨します。SVGの無害化には使えません。

## Cloudflare Workersで使う

Wranglerは `workerd` 向けのエントリーポイントを選び、コンパイル済みのWasmを読み込みます。Node.js互換フラグを有効にする必要はありません。

```ts
import { convert, warmUp } from "kotsubu/lite";

// 最初のリクエストが来る前に、コーデックのコンパイルを済ませる
await warmUp();

export default {
  async fetch(request: Request) {
    if (request.method !== "POST" || !request.body)
      return new Response("POST image bytes", { status: 400 });
    const out = await convert(request.body, { width: 128, height: 128 });
    return new Response(out.data, {
      headers: { "Content-Type": out.contentType },
    });
  },
};
```

[Workerの実装例](examples/worker)にはエラー処理も含めています。ストリーム入力でも上限付きのバッファを使い、リクエストを処理するスレッドでエンコードします。大きな画像や長いアニメーションでは、[CPU時間の上限](https://developers.cloudflare.com/workers/platform/limits/#cpu-time)の10msを超えることがあります。本番で扱う画像でも測定してください。

## 読み込む機能を選ぶ

| インポート | 読み込み | 書き出し |
| --- | --- | --- |
| `kotsubu/lite` | JPEG、PNG、APNG、GIF、WebP、TIFF、BMP、SVG | WebP、JPEG、PNG、軽量化したSVG |
| `kotsubu` | liteの対応形式とAVIF、HEIC | liteの対応形式とAVIF |

どちらもアニメーションのGIF、PNG、WebPを読み込めます。形式ごとに制約があり、たとえば複数フレームの画像は静止画のJPEGに変換できません。

Workerでは、使わないコーデックもアップロード容量に含まれます。実装例のバンドルは、コードを最小化した後の非圧縮サイズで `kotsubu/lite` が約1.87MiB、`kotsubu` が約4.11MiBです。`wrangler deploy --dry-run` でアプリ全体のサイズを確認し、[Workerの上限](https://developers.cloudflare.com/workers/platform/limits/#worker-size)と比較してください。

Node.js 22.19以降のESM、またはWranglerでバンドルするモジュールWorkerで使用できます。形式ごとの制限、ストリーム処理、エラーコードは[APIリファレンス](docs/api.md)を参照してください。

規格どおりのファイルは、[仕様に書いた大きさ](docs/api.md#resource-bounds)までなら必ず変換できます。たとえばJPEGの写真は約5,000万画素までです。メモリが足りることと、SIMDの計算が形式の定義と一致することは、計算機で検査した証明で確かめています。[証明したことと、テストで確かめたこと](docs/correctness.md) (英語) に詳細があります。

## 48枚の画像での測定結果

[![Kotsubuとwasm-image-optimizationの出力サイズとCPU時間の中央値](https://raw.githubusercontent.com/cp-20/kotsubu/main/docs/comparison.svg)](https://cp-20.github.io/kotsubu/)

Q90のWebPに変換すると、合計サイズはKotsubuで原本の15.4%、wasm-image-optimization 2.0.15で19.7%になりました。CPU時間の平均はKotsubuが2.8ms、wasm-image-optimizationが42.0msです。10ms以内に終わったのは、Kotsubuが384回中384回、wasm-image-optimizationが100回でした。Wasmの確保量はKotsubuのほうが少なく、プロセス全体のピークメモリは同程度でした。通常版を1論理CPUで測定した結果です。

[ベンチマーク](https://cp-20.github.io/kotsubu/)では、Q90、Q95、Q100のファイルサイズ、CPU時間、スループット、メモリ使用量、画質を比較できます。公開写真と自動生成した図形・アニメーションを使って[手元で再測定](bench/README.md)できます。測定環境はローカルのworkerdです。Cloudflare本番で計上されるCPU時間とは異なる場合があります。2026年12月に、Q90の変換をWorkers Freeで2度測定したところ、CPU時間は平均2.5msで、98%が10ms以内でした。

## ライセンス

新規コードは[MIT](LICENSE)です。同梱のコーデック、フォント、改変元のコードにはそれぞれのライセンスが適用されます。[依存物の一覧](docs/third-party.md)とnpmパッケージ内の `dist/THIRD_PARTY.txt` を参照してください。LGPLのHEICデコーダーのソースと再リンク手順は `dist/relink/` に同梱しています。

This software is based in part on the work of the Independent JPEG Group.
