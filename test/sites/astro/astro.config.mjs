import cloudflare from "@astrojs/cloudflare";
import node from "@astrojs/node";
import { defineConfig } from "astro/config";
import kotsubu from "kotsubu/astro";

export default defineConfig({ integrations: [kotsubu()], adapter: process.env.ADAPTER === "node" ? node({ mode: "standalone" }) : cloudflare() });
