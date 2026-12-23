# Cryptographic Timestamp Proof — paper_elliptic-schanuel-conjecture-bertolin-waldschmidt (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_elliptic-schanuel-conjecture-bertolin-waldschmidt (v3)`
- **Proof Package Generated:** `2026-12-23 09:40:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `acdbcdbe54880975de979f080cbb597b3f54afc8d053ef13feef80551fa409bc`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:40:33 UTC** (signed by DigiCert, serial `0x81DCA330C96CFF6F99A300559B7E9D3A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `elliptic_schanuel_bertolin_waldschmidt_v3_frozen.pdf` | 748,149 | `dd5967fbce8d7212e5de92733a779a79d98041adc10666d6cf90ce3393ef1661` |
| `elliptic_schanuel_bertolin_waldschmidt_v3.tex` | 111,860 | `d63283a3f6a2cde73742510dc1738309ec1143a2a7e96f6746c191a8e79a7294` |
| `elliptic_schanuel_bertolin_waldschmidt_v3_source.zip` | 33,558 | `85351a287e627db4ab1dcd9a1bb6dcec7a4e3232855557bc02454728686382a6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `acdbcdbe54880975de979f080cbb597b3f54afc8d053ef13feef80551fa409bc`) at **`2026-12-23 09:40:33 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `elliptic_schanuel_bertolin_waldschmidt_v3_frozen.pdf.tsr` certifies `elliptic_schanuel_bertolin_waldschmidt_v3_frozen.pdf` (SHA-256 `dd5967fbce8d7212e5de92733a779a79d98041adc10666d6cf90ce3393ef1661`) at **`2026-12-23 09:40:33 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `acdbcdbe54880975de979f080cbb597b3f54afc8d053ef13feef80551fa409bc`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `elliptic_schanuel_bertolin_waldschmidt_v3_frozen.pdf.ots` certifies `elliptic_schanuel_bertolin_waldschmidt_v3_frozen.pdf` (SHA-256 `dd5967fbce8d7212e5de92733a779a79d98041adc10666d6cf90ce3393ef1661`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25559969
- **GitHub:** https://github.com/david44hello/paper_elliptic-schanuel-conjecture-bertolin-waldschmidt/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25559969`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_elliptic-schanuel-conjecture-bertolin-waldschmidt/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_elliptic-schanuel-conjecture-bertolin-waldschmidt`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_elliptic-schanuel-conjecture-bertolin-waldschmidt (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `elliptic_schanuel_bertolin_waldschmidt_v3_frozen.pdf` and `elliptic_schanuel_bertolin_waldschmidt_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
