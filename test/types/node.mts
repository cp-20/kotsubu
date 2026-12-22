import { Buffer } from "node:buffer";
import { convert, optimize } from "kotsubu";

const input = Buffer.alloc(100);
const output: Uint8Array<ArrayBuffer> = (await convert(input)).data;
const stream = new ReadableStream<Uint8Array>();
await optimize(stream);
const response = await fetch("https://example.org/");
if (response.body) await convert(response.body);
