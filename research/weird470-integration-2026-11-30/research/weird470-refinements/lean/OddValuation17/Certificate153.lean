import OddValuation17.Certificate152

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1224 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 65 84 103 4) chunk1169) (E (S (State.search 6565 8568 103 3) chunk1171) D)) D) (E (P (S (State.search 6305 8232 101 3) chunk1174) D) D)) D) D) D) (E (P (P (P (S (State.search 5785 7560 97 3) chunk1178) D) D) D) D)) D) D) (E (P (P (P (S (State.search 5395 7056 91 3) chunk1183) (E (J 121 (P (P (P (P (S (State.search 480155 635040 131 2) chunk1184) D) (E (J 3847 D) D)) D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (S (State.search 5135 6720 97 3) chunk1190) D) D) D) (E (J 131 (P (P (P (S (State.search 457015 604800 139 2) chunk1191) (E (J 4391 D) D)) D) D)) D)) D) D) (S (State.power 5135 6720 83 1 2) chunk1192)) D) D)) D) D) (E (P (P (S (State.search 4745 6216 79 3) chunk1202) D) D) D)) (E (P (P (P (S (State.search 4615 6048 79 3) chunk1213) D) D) (E (J 271 (P (P (P (P (P D (E (J 9237 D) D)) D) (E (J 17529 D) D)) D) D)) D)) D)) D) (E (P (P (P (P (P (P (P (S (State.search 4355 5712 83 3) chunk1223) D) (E (J 257 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 3265 D) D)) D) (E (J 3919 D) D)) D) D) (E (J 5699 D) D)) (E (J 6751 D) D)) D) D) (E (J 15719 D) D)) D) D)) D)) D) D) (E (J 351 D) D)) (E (J 407 D) D)) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1224 : (State.search 65 84 67 4).Closed :=
  checkCertificate_sound cert_chunk1224 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1225 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 203 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D)) (E (P (P (P (P (P (P D D) D) (E (J 209 D) D)) (E (J 211 D) D)) D) (E (J 217 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 223 D) D)) (E (J 225 D) D)) D) (E (J 231 D) D)) (E (J 235 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 213 D) D)) D) D) D) D) D) (E (J 227 D) D)) (E (J 229 D) D)) D) (E (J 235 D) D)) (E (J 237 D) D)) D) D) D) D) (E (J 255 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 221 D) D)) D) D) D) D) D) (E (J 237 D) D)) (E (J 239 D) D)) D) (E (J 245 D) D)) (E (J 249 D) D)) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1225 : (State.search 3965 5208 173 3).Closed :=
  checkCertificate_sound cert_chunk1225 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1226 : Certificate := (P (P (P (P (P (S (State.search 3965 5208 173 3) chunk1225) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 233 D) D)) D) D) D) D) D) (E (J 249 D) D)) (E (J 253 D) D)) D) (E (J 259 D) D)) (E (J 263 D) D)) D) D) D) D) (E (J 285 D) D)) (E (J 289 D) D)) D) D) (E (J 307 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 227 D) D)) D) D) D) D) D) (E (J 241 D) D)) D) D) D) D) D) (E (J 259 D) D)) (E (J 261 D) D)) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) D) D) (E (J 297 D) D)) (E (J 303 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 343 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1226 : (State.search 3965 5208 163 3).Closed :=
  checkCertificate_sound cert_chunk1226 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1227 : Certificate := (P (P (P (P (P (P (S (State.search 3965 5208 163 3) chunk1226) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 233 D) D)) (E (J 235 D) D)) D) (E (J 239 D) D)) D) D) D) D) D) (E (J 255 D) D)) D) D) D) D) D) (E (J 275 D) D)) (E (J 279 D) D)) D) (E (J 287 D) D)) (E (J 291 D) D)) D) D) D) D) (E (J 319 D) D)) (E (J 325 D) D)) D) D) (E (J 347 D) D)) D) D) (E (J 373 D) D)) D) (E (J 395 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) D) (E (J 247 D) D)) (E (J 249 D) D)) D) (E (J 255 D) D)) D) D) D) D) D) (E (J 273 D) D)) D) D) D) D) D) (E (J 295 D) D)) (E (J 299 D) D)) D) (E (J 309 D) D)) (E (J 315 D) D)) D) D) D) D) (E (J 347 D) D)) (E (J 355 D) D)) D) D) (E (J 381 D) D)) D) D) (E (J 413 D) D)) D) (E (J 439 D) D)) D) D) (E (J 489 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1227 : (State.search 3965 5208 151 3).Closed :=
  checkCertificate_sound cert_chunk1227 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1228 : Certificate := (P (P (P (P (P (P (S (State.search 3965 5208 151 3) chunk1227) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 249 D) D)) D) (E (J 253 D) D)) (E (J 255 D) D)) D) (E (J 261 D) D)) D) D) D) D) D) (E (J 279 D) D)) D) D) D) D) D) (E (J 303 D) D)) (E (J 309 D) D)) D) (E (J 319 D) D)) (E (J 325 D) D)) D) D) D) D) (E (J 357 D) D)) (E (J 365 D) D)) D) D) (E (J 393 D) D)) D) D) (E (J 429 D) D)) D) (E (J 457 D) D)) D) D) (E (J 511 D) D)) D) D) (E (J 587 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 273 D) D)) D) D) (E (J 281 D) D)) D) (E (J 287 D) D)) (E (J 291 D) D)) D) (E (J 299 D) D)) D) D) D) D) D) (E (J 323 D) D)) D) D) D) D) D) (E (J 355 D) D)) (E (J 361 D) D)) D) (E (J 377 D) D)) (E (J 383 D) D)) D) D) D) D) (E (J 431 D) D)) (E (J 443 D) D)) D) D) (E (J 485 D) D)) D) D) (E (J 539 D) D)) D) (E (J 585 D) D)) D) D) (E (J 677 D) D)) D) D) (E (J 817 D) D)) (E (J 881 D) D)) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1228 : (State.search 3965 5208 139 3).Closed :=
  checkCertificate_sound cert_chunk1228 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1229 : Certificate := (P (P (P (P (S (State.search 3965 5208 139 3) chunk1228) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 279 D) D)) (E (J 281 D) D)) D) D) (E (J 291 D) D)) D) (E (J 297 D) D)) (E (J 301 D) D)) D) (E (J 307 D) D)) D) D) D) D) D) (E (J 333 D) D)) D) D) D) D) D) (E (J 369 D) D)) (E (J 377 D) D)) D) (E (J 391 D) D)) (E (J 399 D) D)) D) D) D) D) (E (J 453 D) D)) (E (J 465 D) D)) D) D) (E (J 511 D) D)) D) D) (E (J 571 D) D)) D) (E (J 623 D) D)) D) D) (E (J 729 D) D)) D) D) (E (J 893 D) D)) (E (J 971 D) D)) D) D) D) D) (E (J 1815 D) D)) D)) D) D) (E (J 133 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 307 D) D)) (E (J 311 D) D)) D) D) (E (J 321 D) D)) D) (E (J 329 D) D)) (E (J 333 D) D)) D) (E (J 343 D) D)) D) D) D) D) D) (E (J 375 D) D)) D) D) D) D) D) (E (J 421 D) D)) (E (J 429 D) D)) D) (E (J 451 D) D)) (E (J 461 D) D)) D) D) D) D) (E (J 533 D) D)) (E (J 551 D) D)) D) D) (E (J 615 D) D)) D) D) (E (J 705 D) D)) D) (E (J 787 D) D)) D) D) (E (J 963 D) D)) D) D) (E (J 1271 D) D)) (E (J 1431 D) D)) D) D) D) D) (E (J 4567 D) D)) (E (J 8721 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1229 : (State.search 3965 5208 131 3).Closed :=
  checkCertificate_sound cert_chunk1229 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1230 : Certificate := (P (P (P (P (P (P (S (State.search 3965 5208 131 3) chunk1229) D) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 331 D) D)) (E (J 335 D) D)) D) D) (E (J 349 D) D)) D) (E (J 357 D) D)) (E (J 363 D) D)) D) (E (J 373 D) D)) D) D) D) D) D) (E (J 413 D) D)) D) D) D) D) D) (E (J 467 D) D)) (E (J 479 D) D)) D) (E (J 505 D) D)) (E (J 519 D) D)) D) D) D) D) (E (J 609 D) D)) (E (J 633 D) D)) D) D) (E (J 721 D) D)) D) D) (E (J 847 D) D)) D) (E (J 967 D) D)) D) D) (E (J 1251 D) D)) D) D) (E (J 1823 D) D)) (E (J 2175 D) D)) D) D) D) D)) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1230 : (State.search 3965 5208 119 3).Closed :=
  checkCertificate_sound cert_chunk1230 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1231 : Certificate := (P (P (P (P (P (S (State.search 3965 5208 119 3) chunk1230) D) D) (E (J 161 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 435 D) D)) D) D) (E (J 453 D) D)) D) D) D) D) (E (J 489 D) D)) (E (J 497 D) D)) D) D) (E (J 527 D) D)) D) (E (J 547 D) D)) (E (J 559 D) D)) D) (E (J 585 D) D)) D) D) D) D) D) (E (J 687 D) D)) D) D) D) D) D) (E (J 855 D) D)) (E (J 893 D) D)) D) (E (J 987 D) D)) (E (J 1041 D) D)) D) D) D) D) (E (J 1489 D) D)) (E (J 1637 D) D)) D) D) (E (J 2393 D) D)) D) D) (E (J 4733 D) D)) D) (E (J 15343 D) D))) D)) D) (E (J 169 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 505 D) D)) D) D) (E (J 531 D) D)) D) D) D) D) (E (J 581 D) D)) (E (J 593 D) D)) D) D) (E (J 633 D) D)) D) (E (J 665 D) D)) (E (J 683 D) D)) D) (E (J 721 D) D)) D) D) D) D) D) (E (J 883 D) D)) D) D) D) D) D) (E (J 1181 D) D)) (E (J 1255 D) D)) D) (E (J 1445 D) D)) (E (J 1567 D) D)) D) D) D) D) (E (J 2857 D) D)) (E (J 3465 D) D)) D) D) (E (J 10433 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1231 : (State.search 3965 5208 109 3).Closed :=
  checkCertificate_sound cert_chunk1231 _ (by decide +kernel)

end OddValuation17
