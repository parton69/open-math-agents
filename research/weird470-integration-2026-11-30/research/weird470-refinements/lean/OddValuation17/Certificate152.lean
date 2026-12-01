import OddValuation17.Certificate151

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1216 : Certificate := (P (P (P (P (P (P (S (State.search 4355 5712 149 3) chunk1215) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 219 D) D)) D) D) D) D) D) (E (J 235 D) D)) (E (J 237 D) D)) D) (E (J 243 D) D)) (E (J 247 D) D)) D) D) D) D) (E (J 265 D) D)) (E (J 269 D) D)) D) D) (E (J 285 D) D)) D) D) (E (J 303 D) D)) D) (E (J 317 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 375 D) D)) (E (J 387 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 225 D) D)) D) D) D) D) D) (E (J 241 D) D)) (E (J 243 D) D)) D) (E (J 249 D) D)) (E (J 253 D) D)) D) D) D) D) (E (J 273 D) D)) (E (J 277 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 313 D) D)) D) (E (J 327 D) D)) D) D) (E (J 355 D) D)) D) D) (E (J 389 D) D)) (E (J 403 D) D)) D) D) D) D) (E (J 501 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1216 : (State.search 4355 5712 137 3).Closed :=
  checkCertificate_sound cert_chunk1216 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1217 : Certificate := (P (P (P (P (P (S (State.search 4355 5712 137 3) chunk1216) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 229 D) D)) D) D) D) D) D) (E (J 243 D) D)) D) D) D) D) D) (E (J 261 D) D)) (E (J 265 D) D)) D) (E (J 273 D) D)) (E (J 277 D) D)) D) D) D) D) (E (J 301 D) D)) (E (J 307 D) D)) D) D) (E (J 325 D) D)) D) D) (E (J 349 D) D)) D) (E (J 367 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 447 D) D)) (E (J 465 D) D)) D) D) D) D) (E (J 601 D) D)) (E (J 641 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 235 D) D)) (E (J 237 D) D)) D) (E (J 243 D) D)) D) D) D) D) D) (E (J 259 D) D)) D) D) D) D) D) (E (J 279 D) D)) (E (J 283 D) D)) D) (E (J 291 D) D)) (E (J 297 D) D)) D) D) D) D) (E (J 323 D) D)) (E (J 331 D) D)) D) D) (E (J 353 D) D)) D) D) (E (J 381 D) D)) D) (E (J 403 D) D)) D) D) (E (J 445 D) D)) D) D) (E (J 501 D) D)) (E (J 525 D) D)) D) D) D) D) (E (J 701 D) D)) (E (J 757 D) D)) D) D) (E (J 1009 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1217 : (State.search 4355 5712 127 3).Closed :=
  checkCertificate_sound cert_chunk1217 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1218 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 287 D) D)) (E (J 289 D) D)) D) D) (E (J 299 D) D)) D) (E (J 305 D) D)) (E (J 309 D) D)) D) (E (J 317 D) D)) D) D) D) D) D) (E (J 345 D) D)) D) D) D) D) D) (E (J 383 D) D)) (E (J 389 D) D)) D) (E (J 407 D) D)) (E (J 415 D) D)) D) D) D) D) (E (J 471 D) D)) (E (J 485 D) D)) D) D) (E (J 537 D) D)) D) D) (E (J 603 D) D)) D) (E (J 661 D) D)) D) D) (E (J 783 D) D)) D) D) (E (J 975 D) D)) (E (J 1065 D) D)) D) D) D) D) (E (J 2181 D) D)) (E (J 2823 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1218 : (State.search 492115 651168 135 2).Closed :=
  checkCertificate_sound cert_chunk1218 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1219 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 299 D) D)) D) D) D) D) (E (J 315 D) D)) (E (J 319 D) D)) D) D) (E (J 331 D) D)) D) (E (J 339 D) D)) (E (J 343 D) D)) D) (E (J 353 D) D)) D) D) D) D) D) (E (J 387 D) D)) D) D) D) D) D) (E (J 435 D) D)) (E (J 445 D) D)) D) (E (J 467 D) D)) (E (J 479 D) D)) D) D) D) D) (E (J 557 D) D)) (E (J 577 D) D)) D) D) (E (J 649 D) D)) D) D) (E (J 749 D) D)) D) (E (J 841 D) D)) D) D) (E (J 1045 D) D)) D) D) (E (J 1419 D) D)) (E (J 1623 D) D)) D) D) D) D) (E (J 7325 D) D)) (E (J 31033 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1219 : (State.search 474695 628320 137 2).Closed :=
  checkCertificate_sound cert_chunk1219 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1220 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 4355 5712 127 3) chunk1217) D) D) D) D) D) D) (E (J 129 (P (P (S (State.search 492115 651168 135 2) chunk1218) D) (E (J 44971 D) D))) D)) D) (E (J 135 (S (State.search 474695 628320 137 2) chunk1219)) D)) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 317 D) D)) D) D) D) D) (E (J 333 D) D)) (E (J 337 D) D)) D) D) (E (J 351 D) D)) D) (E (J 359 D) D)) (E (J 365 D) D)) D) (E (J 375 D) D)) D) D) D) D) D) (E (J 415 D) D)) D) D) D) D) D) (E (J 471 D) D)) (E (J 483 D) D)) D) (E (J 507 D) D)) (E (J 523 D) D)) D) D) D) D) (E (J 615 D) D)) (E (J 639 D) D)) D) D) (E (J 729 D) D)) D) D) (E (J 857 D) D)) D) (E (J 981 D) D)) D) D) (E (J 1273 D) D)) D) D) (E (J 1871 D) D)) (E (J 2241 D) D)) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1220 : (State.search 4355 5712 107 3).Closed :=
  checkCertificate_sound cert_chunk1220 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1221 : Certificate := (P (P (S (State.search 4355 5712 107 3) chunk1220) D) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 345 D) D)) D) D) (E (J 357 D) D)) D) D) D) D) (E (J 379 D) D)) (E (J 385 D) D)) D) D) (E (J 401 D) D)) D) (E (J 413 D) D)) (E (J 419 D) D)) D) (E (J 435 D) D)) D) D) D) D) D) (E (J 487 D) D)) D) D) D) D) D) (E (J 567 D) D)) (E (J 583 D) D)) D) (E (J 621 D) D)) (E (J 643 D) D)) D) D) D) D) (E (J 789 D) D)) (E (J 829 D) D)) D) D) (E (J 987 D) D)) D) D) (E (J 1241 D) D)) D) (E (J 1517 D) D)) D) D) (E (J 2345 D) D)) D) D) (E (J 5719 D) D)) (E (J 11551 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1221 : (State.search 4355 5712 103 3).Closed :=
  checkCertificate_sound cert_chunk1221 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1222 : Certificate := (P (P (P (S (State.search 4355 5712 103 3) chunk1221) (E (J 151 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 369 D) D)) D) D) (E (J 383 D) D)) D) D) D) D) (E (J 409 D) D)) (E (J 415 D) D)) D) D) (E (J 433 D) D)) D) (E (J 449 D) D)) (E (J 457 D) D)) D) (E (J 473 D) D)) D) D) D) D) D) (E (J 537 D) D)) D) D) D) D) D) (E (J 635 D) D)) (E (J 657 D) D)) D) (E (J 705 D) D)) (E (J 733 D) D)) D) D) D) D) (E (J 929 D) D)) (E (J 985 D) D)) D) D) (E (J 1217 D) D)) D) D) (E (J 1625 D) D)) D) (E (J 2131 D) D)) D) D) (E (J 4237 D) D)) D) D)) D)) D) (E (J 161 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 435 D) D)) D) D) (E (J 453 D) D)) D) D) D) D) (E (J 489 D) D)) (E (J 499 D) D)) D) D) (E (J 527 D) D)) D) (E (J 547 D) D)) (E (J 559 D) D)) D) (E (J 585 D) D)) D) D) D) D) D) (E (J 687 D) D)) D) D) D) D) D) (E (J 855 D) D)) (E (J 895 D) D)) D) (E (J 987 D) D)) (E (J 1043 D) D)) D) D) D) D) (E (J 1489 D) D)) (E (J 1639 D) D)) D) D) (E (J 2397 D) D)) D) D) (E (J 4743 D) D)) D) (E (J 15447 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1222 : (State.search 4355 5712 97 3).Closed :=
  checkCertificate_sound cert_chunk1222 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1223 : Certificate := (P (P (P (P (P (P (P (S (State.search 4355 5712 97 3) chunk1222) D) D) D) (E (J 189 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 643 D) D)) D) D) (E (J 681 D) D)) D) D) (E (J 723 D) D)) D) D) (E (J 775 D) D)) D) D) D) D) (E (J 889 D) D)) (E (J 917 D) D)) D) D) (E (J 1019 D) D)) D) (E (J 1103 D) D)) (E (J 1151 D) D)) D) (E (J 1265 D) D)) D) D) D) D) D) (E (J 1865 D) D)) D) D) D) D) D) (E (J 3973 D) D)) (E (J 4979 D) D)) D) (E (J 10395 D) D)) (E (J 23685 D) D))) D)) D) D) (E (J 223 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1285 D) D)) (E (J 1331 D) D)) D) D) (E (J 1501 D) D)) D) D) (E (J 1731 D) D)) D) D) (E (J 2061 D) D)) D) D) D) D) (E (J 3119 D) D)) (E (J 3497 D) D)) D) D) (E (J 5599 D) D)) D) (E (J 9617 D) D)) (E (J 15229 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1223 : (State.search 4355 5712 83 3).Closed :=
  checkCertificate_sound cert_chunk1223 _ (by decide +kernel)

end OddValuation17
