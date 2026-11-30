import OddValuation17.Certificate150

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1208 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 261 D) D)) (E (J 263 D) D)) D) D) (E (J 271 D) D)) D) (E (J 277 D) D)) (E (J 279 D) D)) D) (E (J 287 D) D)) D) D) D) D) D) (E (J 309 D) D)) D) D) D) D) D) (E (J 339 D) D)) (E (J 345 D) D)) D) (E (J 357 D) D)) (E (J 365 D) D)) D) D) D) D) (E (J 407 D) D)) (E (J 417 D) D)) D) D) (E (J 453 D) D)) D) D) (E (J 501 D) D)) D) (E (J 541 D) D)) D) D) (E (J 619 D) D)) D) D) (E (J 733 D) D)) (E (J 783 D) D)) D) D) D) D) (E (J 1257 D) D)) (E (J 1447 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1208 : (State.search 493805 653184 133 2).Closed :=
  checkCertificate_sound cert_chunk1208 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1209 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 275 D) D)) D) D) D) D) (E (J 289 D) D)) (E (J 291 D) D)) D) D) (E (J 301 D) D)) D) (E (J 307 D) D)) (E (J 311 D) D)) D) (E (J 319 D) D)) D) D) D) D) D) (E (J 347 D) D)) D) D) D) D) D) (E (J 385 D) D)) (E (J 393 D) D)) D) (E (J 409 D) D)) (E (J 419 D) D)) D) D) D) D) (E (J 477 D) D)) (E (J 491 D) D)) D) D) (E (J 543 D) D)) D) D) (E (J 611 D) D)) D) (E (J 671 D) D)) D) D) (E (J 797 D) D)) D) D) (E (J 995 D) D)) (E (J 1091 D) D)) D) D) D) D) (E (J 2293 D) D)) (E (J 3015 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1209 : (State.search 475345 628992 137 2).Closed :=
  checkCertificate_sound cert_chunk1209 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1210 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 291 D) D)) D) D) D) D) (E (J 305 D) D)) (E (J 309 D) D)) D) D) (E (J 319 D) D)) D) (E (J 327 D) D)) (E (J 331 D) D)) D) (E (J 339 D) D)) D) D) D) D) D) (E (J 371 D) D)) D) D) D) D) D) (E (J 415 D) D)) (E (J 425 D) D)) D) (E (J 445 D) D)) (E (J 455 D) D)) D) D) D) D) (E (J 525 D) D)) (E (J 543 D) D)) D) D) (E (J 605 D) D)) D) D) (E (J 693 D) D)) D) (E (J 771 D) D)) D) D) (E (J 939 D) D)) D) D) (E (J 1229 D) D)) (E (J 1379 D) D)) D) D) D) D) (E (J 4073 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1210 : (State.search 466115 616896 139 2).Closed :=
  checkCertificate_sound cert_chunk1210 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1211 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 319 D) D)) D) D) (E (J 329 D) D)) D) D) D) D) (E (J 349 D) D)) (E (J 353 D) D)) D) D) (E (J 367 D) D)) D) (E (J 377 D) D)) (E (J 383 D) D)) D) (E (J 393 D) D)) D) D) D) D) D) (E (J 437 D) D)) D) D) D) D) D) (E (J 501 D) D)) (E (J 513 D) D)) D) (E (J 543 D) D)) (E (J 559 D) D)) D) D) D) D) (E (J 667 D) D)) (E (J 695 D) D)) D) D) (E (J 801 D) D)) D) D) (E (J 961 D) D)) D) (E (J 1119 D) D)) D) D) (E (J 1513 D) D)) D) D) (E (J 2443 D) D)) (E (J 3117 D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1211 : (State.search 447655 592704 143 2).Closed :=
  checkCertificate_sound cert_chunk1211 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1212 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 4615 6048 127 3) chunk1205) D) D) D) D) D) D) (E (J 117 (P (S (State.search 521495 689472 121 2) chunk1206) D)) D)) D) (E (J 121 (P (P (P (P (S (State.search 503035 665280 131 2) chunk1207) D) (E (J 3441 D) D)) D) D)) D)) (E (J 125 (P (P (P (S (State.search 493805 653184 133 2) chunk1208) (E (J 2783 D) D)) D) (E (J 8281 D) D))) D)) D) (E (J 131 (P (P (S (State.search 475345 628992 137 2) chunk1209) D) D)) D)) (E (J 133 (P (P (S (State.search 466115 616896 139 2) chunk1210) (E (J 7079 D) D)) D)) D)) D) (E (J 141 (S (State.search 447655 592704 143 2) chunk1211)) D)) D) D) D) (E (J 163 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 435 D) D)) D) D) (E (J 453 D) D)) D) D) (E (J 471 D) D)) D) D) D) D) (E (J 511 D) D)) (E (J 521 D) D)) D) D) (E (J 551 D) D)) D) (E (J 575 D) D)) (E (J 589 D) D)) D) (E (J 617 D) D)) D) D) D) D) D) (E (J 733 D) D)) D) D) D) D) D) (E (J 925 D) D)) (E (J 971 D) D)) D) (E (J 1081 D) D)) (E (J 1147 D) D)) D) D) D) D) (E (J 1713 D) D)) (E (J 1915 D) D)) D) D) (E (J 3037 D) D)) D) D) (E (J 8141 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1212 : (State.search 4615 6048 89 3).Closed :=
  checkCertificate_sound cert_chunk1212 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1213 : Certificate := (P (P (P (P (P (S (State.search 4615 6048 89 3) chunk1212) D) D) (E (J 187 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 621 D) D)) (E (J 633 D) D)) D) D) (E (J 669 D) D)) D) D) (E (J 711 D) D)) D) D) (E (J 761 D) D)) D) D) D) D) (E (J 869 D) D)) (E (J 897 D) D)) D) D) (E (J 993 D) D)) D) (E (J 1071 D) D)) (E (J 1117 D) D)) D) (E (J 1225 D) D)) D) D) D) D) D) (E (J 1779 D) D)) D) D) D) D) D) (E (J 3603 D) D)) (E (J 4409 D) D)) D) (E (J 8187 D) D)) (E (J 14667 D) D)) D)) D)) D) (E (J 211 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 995 D) D)) (E (J 1023 D) D)) D) D) (E (J 1121 D) D)) D) D) (E (J 1243 D) D)) D) D) (E (J 1405 D) D)) D) D) D) D) (E (J 1829 D) D)) (E (J 1953 D) D)) D) D) (E (J 2469 D) D)) D) (E (J 3027 D) D)) (E (J 3425 D) D)) D) (E (J 4689 D) D)) D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1213 : (State.search 4615 6048 79 3).Closed :=
  checkCertificate_sound cert_chunk1213 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1214 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 187 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 193 D) D)) (E (J 195 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 201 D) D)) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 195 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 229 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) (E (J 203 D) D)) (E (J 205 D) D)) D) D) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) (E (J 231 D) D)) D) D) (E (J 243 D) D)) D) (E (J 251 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1214 : (State.search 4355 5712 157 3).Closed :=
  checkCertificate_sound cert_chunk1214 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1215 : Certificate := (P (P (P (P (S (State.search 4355 5712 157 3) chunk1214) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 207 D) D)) (E (J 209 D) D)) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 231 D) D)) (E (J 233 D) D)) D) D) (E (J 245 D) D)) D) D) (E (J 259 D) D)) D) (E (J 269 D) D)) D) D) (E (J 287 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 211 D) D)) (E (J 213 D) D)) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) D) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) (E (J 275 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 317 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1215 : (State.search 4355 5712 149 3).Closed :=
  checkCertificate_sound cert_chunk1215 _ (by decide +kernel)

end OddValuation17
