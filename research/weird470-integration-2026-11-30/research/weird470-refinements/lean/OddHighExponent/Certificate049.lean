import OddHighExponent.Certificate048

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk392 : Certificate := (P (P (P (P (P (P (S (State.search 3515 4560 59 3) chunk391) D) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 231 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 251 D) D)) D) D) D) D) D) (E (J 271 D) D)) (E (J 273 D) D)) D) (E (J 283 D) D)) (E (J 287 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 319 D) D)) D) D) (E (J 339 D) D)) D) D) (E (J 365 D) D)) D) (E (J 385 D) D)) D) D) (E (J 423 D) D)) D) D) (E (J 475 D) D)) (E (J 495 D) D)) D) D) D) D) (E (J 649 D) D)) (E (J 697 D) D)) D) D) (E (J 907 D) D)) D) (E (J 1157 D) D)) D) D) D) D) D) D)) (E (J 119 D) D))) D) D) (E (J 157 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 453 D) D)) (E (J 461 D) D)) D) D) (E (J 485 D) D)) D) (E (J 503 D) D)) (E (J 513 D) D)) D) (E (J 533 D) D)) D) D) D) D) D) (E (J 617 D) D)) D) D) D) D) D) (E (J 749 D) D)) (E (J 779 D) D)) D) (E (J 849 D) D)) (E (J 889 D) D)) D) D) D) D) (E (J 1195 D) D)) (E (J 1291 D) D)) D) D) (E (J 1719 D) D)) D) D) (E (J 2663 D) D)) D) (E (J 4359 D) D)) D) D)) (E (J 167 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk392 : (State.search 3515 4560 47 3).Closed :=
  checkCertificate_sound cert_chunk392 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk393 : Certificate := (P (P (P (S (State.search 95 120 43 4) chunk385) (E (P (P (S (State.search 3895 5040 47 3) chunk388) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 351 D) D)) (E (J 357 D) D)) D) D) (E (J 371 D) D)) D) (E (J 381 D) D)) (E (J 387 D) D)) D) (E (J 399 D) D)) D) D) D) D) D) (E (J 443 D) D)) D) D) D) D) D) (E (J 507 D) D)) (E (J 521 D) D)) D) (E (J 551 D) D)) (E (J 569 D) D)) D) D) D) D) (E (J 679 D) D)) (E (J 709 D) D)) D) D) (E (J 821 D) D)) D) D) (E (J 989 D) D)) D) (E (J 1157 D) D)) D) D) (E (J 1585 D) D)) D) D) (E (J 2635 D) D)) (E (J 3433 D) D)) D) D) D)) (E (J 153 D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 119 D) D)) D) (E (J 155 D) D)) D))) D) (E (P (P (P (P (S (State.search 3515 4560 47 3) chunk392) D) (E (J 225 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 2307 D) D)) D) D) D) D) (E (J 3721 D) D)) (E (J 4271 D) D)) D) D) (E (J 7887 D) D)) D) (E (J 19173 D) D)) (E (J 72217 D) D))) (E (J 257 D) D))) (E (J 301 D) (E (J 367 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 175 D) D)) D) (E (J 269 D) D)) (E (J 385 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk393 : (State.search 95 120 37 4).Closed :=
  checkCertificate_sound cert_chunk393 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk394 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 157 D) D)) (E (J 159 D) D)) D) D) (E (J 169 D) D)) D) (E (J 177 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 171 D) D)) (E (J 173 D) D)) D) D) (E (J 185 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 237 D) D)) D) (E (J 257 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) (E (J 197 D) D)) D) (E (J 207 D) D)) D) D) D) D) D) D) (E (J 259 D) D)) D) (E (J 283 D) D)) (E (J 297 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk394 : (State.search 2945 3840 103 3).Closed :=
  checkCertificate_sound cert_chunk394 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk395 : Certificate := (P (P (P (P (P (P (P (S (State.search 2945 3840 103 3) chunk394) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 169 D) D)) (E (J 173 D) D)) D) D) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) (E (J 205 D) D)) D) (E (J 215 D) D)) D) D) D) D) D) D) (E (J 273 D) D)) D) (E (J 299 D) D)) (E (J 315 D) D)) D) (E (J 357 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 167 D) D)) D) D) (E (J 175 D) D)) D) D) (E (J 183 D) D)) (E (J 185 D) D)) D) D) D) D) (E (J 203 D) D)) (E (J 209 D) D)) D) D) (E (J 223 D) D)) D) (E (J 237 D) D)) D) D) D) D) D) D) (E (J 307 D) D)) D) (E (J 341 D) D)) (E (J 361 D) D)) D) (E (J 417 D) D)) (E (J 453 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) (E (J 223 D) D)) D) D) D) D) (E (J 251 D) D)) (E (J 257 D) D)) D) D) (E (J 281 D) D)) D) (E (J 303 D) D)) D) D) D) D) D) D) (E (J 427 D) D)) D) (E (J 497 D) D)) (E (J 543 D) D)) D) (E (J 673 D) D)) (E (J 773 D) D)) D) (E (J 1125 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk395 : (State.search 2945 3840 89 3).Closed :=
  checkCertificate_sound cert_chunk395 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk396 : Certificate := (P (P (P (P (P (S (State.search 2945 3840 89 3) chunk395) D) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 229 D) D)) D) (E (J 237 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 267 D) D)) (E (J 273 D) D)) D) D) D) D) (E (J 315 D) D)) (E (J 325 D) D)) D) D) (E (J 365 D) D)) D) (E (J 399 D) D)) D) D) D) D) D) D) (E (J 653 D) D)) D) (E (J 827 D) D)) (E (J 961 D) D)) D) (E (J 1469 D) D)) (E (J 2041 D) D)) D) (E (J 11649 D) D))) D)) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 211 D) D)) (E (J 213 D) D)) D) (E (J 219 D) D)) (E (J 221 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) D) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) (E (J 275 D) D)) D) D) (E (J 295 D) D)) D) D) (E (J 319 D) D)) (E (J 327 D) D)) D) D) D) D) (E (J 389 D) D)) (E (J 405 D) D)) D) D) (E (J 467 D) D)) D) (E (J 527 D) D)) D) D) D) D) D) D) (E (J 1075 D) D)) D) (E (J 1647 D) D)) (E (J 2285 D) D)) D) (E (J 12847 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk396 : (State.search 2945 3840 79 3).Closed :=
  checkCertificate_sound cert_chunk396 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk397 : Certificate := (P (P (P (P (S (State.search 2945 3840 79 3) chunk396) D) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 251 D) D)) D) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) (E (J 281 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 311 D) D)) (E (J 317 D) D)) D) D) (E (J 339 D) D)) D) D) (E (J 365 D) D)) D) (E (J 385 D) D)) D) D) (E (J 423 D) D)) D) D) (E (J 473 D) D)) (E (J 493 D) D)) D) D) D) D) (E (J 647 D) D)) (E (J 693 D) D)) D) D) (E (J 901 D) D)) D) (E (J 1149 D) D)) D) D) D) D) D) D)) D)) (E (J 119 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 251 D) D)) (E (J 253 D) D)) D) (E (J 259 D) D)) D) D) D) D) D) (E (J 277 D) D)) D) D) D) D) D) (E (J 301 D) D)) (E (J 305 D) D)) D) (E (J 315 D) D)) (E (J 321 D) D)) D) D) D) D) (E (J 353 D) D)) (E (J 361 D) D)) D) D) (E (J 389 D) D)) D) D) (E (J 423 D) D)) D) (E (J 451 D) D)) D) D) (E (J 503 D) D)) D) D) (E (J 577 D) D)) (E (J 609 D) D)) D) D) D) D) (E (J 859 D) D)) (E (J 943 D) D)) D) D) (E (J 1373 D) D)) D) (E (J 2045 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk397 : (State.search 2945 3840 71 3).Closed :=
  checkCertificate_sound cert_chunk397 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk398 : Certificate := (P (P (P (P (P (P (S (State.search 2945 3840 71 3) chunk397) D) (E (J 131 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 309 D) D)) D) (E (J 317 D) D)) (E (J 321 D) D)) D) (E (J 329 D) D)) D) D) D) D) D) (E (J 359 D) D)) D) D) D) D) D) (E (J 401 D) D)) (E (J 409 D) D)) D) (E (J 427 D) D)) (E (J 437 D) D)) D) D) D) D) (E (J 501 D) D)) (E (J 517 D) D)) D) D) (E (J 575 D) D)) D) D) (E (J 651 D) D)) D) (E (J 721 D) D)) D) D) (E (J 865 D) D)) D) D) (E (J 1107 D) D)) (E (J 1227 D) D)) D) D) D) D) (E (J 2985 D) D)) (E (J 4335 D) D)) D) D)) D)) D) D) (E (J 163 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 521 D) D)) (E (J 531 D) D)) D) D) (E (J 563 D) D)) D) (E (J 587 D) D)) (E (J 601 D) D)) D) (E (J 631 D) D)) D) D) D) D) D) (E (J 751 D) D)) D) D) D) D) D) (E (J 957 D) D)) (E (J 1005 D) D)) D) (E (J 1123 D) D)) (E (J 1195 D) D)) D) D) D) D) (E (J 1823 D) D)) (E (J 2053 D) D)) D) D) (E (J 3397 D) D)) D) D) (E (J 11385 D) D)) D)) D)) (E (J 179 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 729 D) D)) (E (J 747 D) D)) D) D) (E (J 813 D) D)) D) (E (J 865 D) D)) (E (J 895 D) D)) D) (E (J 963 D) D)) D) D) D) D) D) (E (J 1277 D) D)) D) D) D) D) D) (E (J 2005 D) D)) (E (J 2231 D) D)) D) (E (J 2911 D) D)) (E (J 3455 D) D)) D) D) D) D) (E (J 570969 D) D))) (E (J 189 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk398 : (State.search 2945 3840 59 3).Closed :=
  checkCertificate_sound cert_chunk398 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk399 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (P (P (P (P (P (P (P D D) (E (J 155 D) D)) (E (J 159 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 159 D) D)) (E (J 161 D) D)) D) D) D) D) (E (J 175 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) D)) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) D) D) (E (J 185 D) D)) (E (J 189 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 167 D) D)) D) D) (E (J 175 D) D)) (E (J 177 D) D)) D) D) D) D) (E (J 193 D) D)) (E (J 197 D) D)) D) D) (E (J 211 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) D) (E (J 185 D) D)) D) (E (J 191 D) D)) D) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) (E (J 213 D) D)) D) D) D) D) (E (J 239 D) D)) (E (J 245 D) D)) D) D) (E (J 267 D) D)) D) (E (J 285 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 259 D) D)) (E (J 265 D) D)) D) D) (E (J 291 D) D)) D) (E (J 313 D) D)) D) D) D) D) D) D) (E (J 449 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk399 : (State.search 2755 3600 109 3).Closed :=
  checkCertificate_sound cert_chunk399 _ (by decide +kernel)

end OddHighExponent
