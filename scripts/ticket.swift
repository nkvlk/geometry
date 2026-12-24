// swift scripts/ticket.swift 7 [путь-к-PDF] [папка-для-PNG]
import Foundation
import PDFKit
import AppKit

let pages = [4,8,10,12,13,15,17,19,21,22,24,25,27,29,32,35,37,39,40,41,
             43,45,47,49,50,52,54,56,58,61,63,65,67,69,72,75,87]
let args = CommandLine.arguments
func stop(_ message: String) -> Never {
    FileHandle.standardError.write(Data((message + "\n").utf8))
    exit(1)
}
guard (2...4).contains(args.count), let n = Int(args[1]), (1...36).contains(n) else {
    stop("swift scripts/ticket.swift НОМЕР [PDF] [папка-для-PNG]")
}
let root = URL(fileURLWithPath: #filePath).deletingLastPathComponent().deletingLastPathComponent()
let source = args.count > 2 ? URL(fileURLWithPath: args[2]) :
    root.appendingPathComponent("Геометрия-билеты.pdf")
guard let doc = PDFDocument(url: source), doc.pageCount == 87 else {
    stop("Нужен сборник на 87 страницах. Проверьте путь и версию PDF.")
}
for p in pages[n-1]..<pages[n] {
    guard let page = doc.page(at: p) else { stop("Отсутствует страница \(p+1)") }
    print("\n=== Билет \(n), с. \(p), страница PDF \(p+1) ===\n")
    print(page.string ?? "")
    if args.count == 4 {
        let directory = URL(fileURLWithPath: args[3], isDirectory: true)
        try FileManager.default.createDirectory(at: directory, withIntermediateDirectories: true)
        let size = page.bounds(for: .mediaBox).size
        let image = page.thumbnail(of: NSSize(width: 1080, height: 1080*size.height/size.width),
                                   for: .mediaBox)
        guard let tiff = image.tiffRepresentation,
              let png = NSBitmapImageRep(data: tiff)?.representation(using: .png, properties: [:])
        else { stop("Не удалось отрисовать страницу \(p+1)") }
        try png.write(to: directory.appendingPathComponent("page-\(p+1).png"), options: .withoutOverwriting)
    }
}
